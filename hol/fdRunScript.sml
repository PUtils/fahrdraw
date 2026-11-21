(* Barrier-free kernels, generically: a statement without a barrier, run by one thread on its own, ends where a big-step function of
   its registers and the memory says (bexec), in as many steps as its rank allows. With nanoFahr's dispatch_sweep this makes a
   barrier-free dispatch its threads run one after another, each to its end. *)
Theory fdRun
Ancestors
  gpuMachine gpuSched gpuSweep list arithmetic combin
Libs
  wordsLib

(* ---- One thread on its own ---- *)

(* A step a thread takes on its own, with the memory: anything but finishing or waiting at a barrier. *)
Definition lstep_def:
  lstep env (th, (m : aloc -> word32)) (th', m') <=>
    (kstep env th = ALocal th' /\ m' = m) \/
    (?a f. kstep env th = ARead a f /\ th' = f (m a) /\ m' = m) \/
    (?a f. kstep env th = AUpdate a f th' /\ m' = (a =+ f (m a)) m)
End

(* Iterating a loop body: k turns left, the next count i. *)
Definition liter_def:
  liter r f 0 i thm = thm /\
  liter r f (SUC k) i ((th : thread), (m : aloc -> word32)) = liter r f k (i + 1) (f (setreg r (n2w i) th, m))
End

(* A statement run to its end by thread th on memory m: the thread's registers after, and the memory. *)
Definition bexec_def:
  bexec Skip env th m = (th, m) /\
  bexec Barrier env th m = (th, m) /\
  bexec (Set r e) env th m = (setreg r (eval env th e) th, m) /\
  bexec (Load r sp e) env th m =
    (case resolve env th sp (w2n (eval env th e)) of
       NONE => (setreg r 0w th, m)
     | SOME a => (setreg r (m a) th, m)) /\
  bexec (Store sp e1 e2) env th m =
    (case resolve env th sp (w2n (eval env th e1)) of
       NONE => (th, m)
     | SOME a => (th, (a =+ eval env th e2) m)) /\
  bexec (Atomic op sp e1 e2) env th m =
    (case resolve env th sp (w2n (eval env th e1)) of
       NONE => (th, m)
     | SOME a => (th, (a =+ aop op (eval env th e2) (m a)) m)) /\
  bexec (Seq s1 s2) env th m = (let (th1, m1) = bexec s1 env th m in bexec s2 env th1 m1) /\
  bexec (If e s1 s2) env th m = (if eval env th e <> 0w then bexec s1 env th m else bexec s2 env th m) /\
  bexec (Loop r k s) env th m = liter r (\(th, m). bexec s env th m) (bound env k) 0 (th, m)
End

(* ---- What a thread's frames do not touch ---- *)

Theorem eval_cont:
  !e. eval env (th with cont := c) e = eval env th e
Proof
  Induct >> rw[eval_def]
QED

Theorem resolve_cont:
  resolve env (th with cont := c) sp i = resolve env th sp i
Proof
  Cases_on `sp` >> rw[resolve_def]
QED

Theorem setreg_cont:
  setreg r v (th with cont := c) = (setreg r v th) with cont := c /\ (setreg r v th).cont = th.cont /\
  (setreg r v th).tid = th.tid
Proof
  rw[setreg_def, thread_component_equality]
QED

Theorem liter_cont:
  (!th m. (FST (f (th, m))).cont = th.cont) ==> !k i th m. (FST (liter r f k i (th, m))).cont = th.cont
Proof
  strip_tac >> Induct >> rw[liter_def] >> Cases_on `f (setreg r (n2w i) th, m)` >>
  first_x_assum (qspecl_then [`i + 1`, `q`, `r'`] mp_tac) >> rw[] >>
  first_x_assum (qspecl_then [`setreg r (n2w i) th`, `m`] mp_tac) >> rw[setreg_cont]
QED

Theorem bexec_cont:
  !s th m. (FST (bexec s env th m)).cont = th.cont
Proof
  Induct >> rw[bexec_def, setreg_cont] >> rpt CASE_TAC >> rw[setreg_cont]
  >- (Cases_on `bexec s env th m` >> fs[] >> metis_tac[pairTheory.FST])
  >- (qmatch_goalsub_abbrev_tac `liter rr ff kk 0 _` >> qspecl_then [`ff`, `rr`] mp_tac (Q.GENL [`f`, `r`] liter_cont) >>
      impl_tac >- (rw[Abbr `ff`] >> pairarg_tac >> fs[] >> metis_tac[pairTheory.FST]) >> rw[])
QED

(* ---- The thread's own steps reach bexec ---- *)

val ls_tac = simp[kstep_def, eval_cont, resolve_cont, setreg_cont];

Theorem lstep_one:
  kstep env th = ALocal th' ==> RTC (lstep env) (th, m) (th', m)
Proof
  rw[] >> irule relationTheory.RTC_SINGLE >> simp[lstep_def]
QED

Theorem cont_cont[simp]:
  (th with cont := a) with cont := b = th with cont := b
Proof
  simp[thread_component_equality]
QED

Theorem step_rtc:
  (?y. R x y /\ RTC R y z) ==> RTC R x z
Proof
  metis_tac[relationTheory.RTC_RULES]
QED

Theorem liter_steps:
  (!th m c. RTC (lstep env) (th with cont := Run s :: c, m) ((FST (bexec s env th m)) with cont := c, SND (bexec s env th m))) ==>
  !k i th m c. RTC (lstep env) (th with cont := Iter r i (i + k) s :: c, m)
                 ((FST (liter r (\(th, m). bexec s env th m) k i (th, m))) with cont := c,
                  SND (liter r (\(th, m). bexec s env th m) k i (th, m)))
Proof
  strip_tac >> Induct
  >- (rw[liter_def] >> irule lstep_one >> simp[kstep_def]) >>
  rw[liter_def] >>
  qabbrev_tac `th0 = setreg r (n2w i) th` >>
  Cases_on `bexec s env th0 m` >> simp[] >>
  irule relationTheory.RTC_RTC >>
  qexists_tac `(th0 with cont := Run s :: Iter r (i + 1) (i + SUC k) s :: c, m)` >> conj_tac
  >- (irule lstep_one >> simp[kstep_def, Abbr `th0`, setreg_cont] >> simp[setreg_def, thread_component_equality]) >>
  irule relationTheory.RTC_RTC >> qexists_tac `(q with cont := Iter r (i + 1) (i + SUC k) s :: c, r')` >> conj_tac
  >- (first_x_assum (qspecl_then [`th0`, `m`, `Iter r (i + 1) (i + SUC k) s :: c`] mp_tac) >> simp[]) >>
  `i + SUC k = (i + 1) + k` by decide_tac >> pop_assum SUBST1_TAC >> first_x_assum irule
QED

Theorem bexec_steps:
  !s th m c. barrier_free s ==>
    RTC (lstep env) (th with cont := Run s :: c, m) ((FST (bexec s env th m)) with cont := c, SND (bexec s env th m))
Proof
  Induct >> rw[barrier_free_def, bexec_def] >>
  FIRST [
    (* Skip, Set, Load, Store, Atomic: one step *)
    rpt CASE_TAC >> irule relationTheory.RTC_SINGLE >>
      fs[lstep_def, kstep_def, eval_cont, resolve_cont, setreg_cont, thread_component_equality, setreg_def] >> NO_TAC,
    (* Seq *)
    Cases_on `bexec s env th m` >> simp[] >>
      irule step_rtc >> qexists_tac `(th with cont := Run s :: Run s' :: c, m)` >> conj_tac
      >- (simp[lstep_def, kstep_def, thread_component_equality]) >>
      irule relationTheory.RTC_RTC >> qexists_tac `(q with cont := Run s' :: c, r)` >> conj_tac
      >- (qpat_assum `!th m c. barrier_free s ==> _` (qspecl_then [`th`, `m`, `Run s' :: c`] mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >> qpat_assum `bexec s env th m = _` (fn eq => rewrite_tac [eq]) >> simp[]) >>
      qpat_assum `!th m c. barrier_free s' ==> _` (qspecl_then [`q`, `r`, `c`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> simp[] >> NO_TAC,
    (* If *)
    irule step_rtc >> qexists_tac `(th with cont := Run (if eval env th e <> 0w then s else s') :: c, m)` >> conj_tac
      >- (fs[lstep_def, kstep_def, eval_cont, thread_component_equality]) >>
      fs[] >> first_x_assum irule >> simp[] >> NO_TAC,
    (* Loop *)
    irule step_rtc >> qexists_tac `(th with cont := Iter n0 0 (0 + bound env n) s :: c, m)` >> conj_tac
      >- (simp[lstep_def, kstep_def, thread_component_equality]) >>
      irule liter_steps >> rw[] >> first_x_assum irule >> simp[]]
QED

(* ---- Counting the steps ---- *)

Theorem lstep_rank:
  lstep env (x, m) (y, m') ==> trank env y < trank env x
Proof
  assume_tac (kstep_ranked |> REWRITE_RULE [ranked_def] |> Q.SPEC `x`) >> rw[lstep_def] >> fs[]
QED

Theorem rtc_nrc:
  !a b. RTC (lstep env) a b ==> ?n. NRC (lstep env) n a b /\ n + trank env (FST b) <= trank env (FST a)
Proof
  ho_match_mp_tac relationTheory.RTC_INDUCT >> rw[]
  >- (qexists_tac `0` >> simp[]) >>
  qexists_tac `SUC n` >> simp[arithmeticTheory.NRC] >> conj_tac >- metis_tac[] >>
  Cases_on `a` >> Cases_on `a'` >> imp_res_tac lstep_rank >> fs[]
QED

(* ---- A thread's own steps are the interpreter's schedule's ---- *)

Theorem lstep_tstep:
  lstep env (s.ls t, s.m) (y, m') ==>
  tstep (kstep env) t s = s with <| ls := (t =+ y) s.ls ; m := m' |> /\
  kstep env (s.ls t) <> ADone /\ !x. kstep env (s.ls t) <> ABar x
Proof
  rw[lstep_def, tstep_def] >> simp[gpuMachineTheory.sys_component_equality]
QED

Theorem seg_nrc:
  !n s k y m'. NRC (lstep env) n (s.ls t, s.m) (y, m') /\ y.cont = [] /\ n <= k ==>
               seg (kstep env) t k s = s with <| ls := (t =+ y) s.ls ; m := m' |>
Proof
  Induct
  >- (rw[] >> `kstep env (s.ls t) = ADone` by simp[kstep_def] >>
      Cases_on `k` >> simp[seg_def, gpuMachineTheory.sys_component_equality, APPLY_UPDATE_ID]) >>
  rw[arithmeticTheory.NRC] >> Cases_on `k` >> fs[] >> Cases_on `z` >>
  drule lstep_tstep >> strip_tac >>
  simp[seg_def] >> Cases_on `kstep env (s.ls t)` >> fs[] >>
  first_x_assum (qspecl_then [`s with <|ls := (t =+ q) s.ls; m := r|>`, `n'`, `y`, `m'`] mp_tac) >>
  simp[APPLY_UPDATE_THM] >> rw[] >> simp[gpuMachineTheory.sys_component_equality, UPDATE_EQ]
QED

(* ---- A barrier-free dispatch: its threads one after another ---- *)

Theorem run_kstep:
  th.cont = Run b :: c /\ barrier_free b ==> kstep env th <> ADone /\ !x. kstep env th <> ABar x
Proof
  strip_tac >> simp[kstep_def] >> Cases_on `b` >> fs[barrier_free_def] >> rpt CASE_TAC >> simp[]
QED

Theorem done_kstep:
  th.cont = [] ==> kstep env th = ADone
Proof
  simp[kstep_def]
QED

Theorem srank_pos:
  !s. 1 <= srank env s
Proof
  Induct >> simp[srank_def]
QED

(* What each thread's run needs: from memory Q u holds of, thread u, started at the body, runs on its own to its end, leaving memory
   Q (u + 1) holds of. *)
Definition runs_def:
  runs env kern N Q <=>
    !u m. u < N /\ Q u m ==> ?y m'. RTC (lstep env) (init_thread kern u, m) (y, m') /\ y.cont = [] /\ Q (u + 1) m'
End

Theorem visit_seg:
  runs env kern N Q /\ barrier_free kern.body /\ srank env kern.body <= k /\ t < N /\ s.ls t = init_thread kern t /\ Q t s.m ==>
  ?y m'. y.cont = [] /\ Q (t + 1) m' /\ visit (kstep env) k t s = s with <| ls := (t =+ y) s.ls ; m := m' |>
Proof
  rw[runs_def] >> first_x_assum (qspecl_then [`t`, `s.m`] mp_tac) >> simp[] >> strip_tac >>
  drule rtc_nrc >> simp[] >> strip_tac >>
  `trank env (init_thread kern t) = srank env kern.body` by simp[init_thread_def, trank_def, frank_def] >>
  qexistsl_tac [`y`, `m'`] >> simp[] >>
  `(init_thread kern t).cont = [Run kern.body]` by simp[init_thread_def] >>
  `kstep env (init_thread kern t) <> ADone /\ !x. kstep env (init_thread kern t) <> ABar x` by metis_tac[run_kstep] >>
  simp[visit_def] >> Cases_on `kstep env (init_thread kern t)` >> fs[] >>
  irule seg_nrc >> fs[] >> qexists_tac `n` >> fs[]
QED

Theorem sweep_seq:
  !j t s. runs env kern N Q /\ barrier_free kern.body /\ srank env kern.body <= k /\ t + j <= N /\
          (!i. i < j ==> s.ls (t + i) = init_thread kern (t + i)) /\ Q t s.m ==>
          Q (t + j) (sweep (kstep env) k t j s).m /\
          (!i. i < j ==> ((sweep (kstep env) k t j s).ls (t + i)).cont = []) /\
          (!u. u < t \/ t + j <= u ==> (sweep (kstep env) k t j s).ls u = s.ls u)
Proof
  Induct >> simp[sweep_def] >> rpt gen_tac >> strip_tac >>
  `s.ls t = init_thread kern t` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  qspecl_then [`t`, `s`] mp_tac (Q.GENL [`t`, `s`] visit_seg) >> simp[] >> strip_tac >> simp[] >>
  first_x_assum (qspecl_then [`t + 1`, `s with <|ls := (t =+ y) s.ls; m := m'|>`] mp_tac) >>
  impl_tac >- (simp[APPLY_UPDATE_THM] >> rw[] >> first_x_assum (qspec_then `i + 1` mp_tac) >> simp[]) >>
  strip_tac >> `t + SUC j = t + 1 + j` by decide_tac >> simp[] >> rpt conj_tac
  >- (`j + (t + 1) = t + 1 + j` by decide_tac >> fs[])
  >- (Cases >> rw[] >>
      TRY (qpat_x_assum `!u. u < t + 1 \/ _ ==> _` (qspec_then `t` mp_tac) >> simp[APPLY_UPDATE_THM] >> NO_TAC) >>
      qpat_x_assum `!i. i < j ==> _` (qspec_then `n` mp_tac) >> simp[ADD1])
  >> rw[] >> qpat_x_assum `!u. u < t + 1 \/ _ ==> _` (qspec_then `u` mp_tac) >> simp[APPLY_UPDATE_THM]
QED

Theorem phases_seq:
  runs env kern N Q /\ barrier_free kern.body /\ srank env kern.body <= k /\ 0 < gs /\ g * gs + gs <= N /\
  (!i. i < gs ==> s.ls (g * gs + i) = init_thread kern (g * gs + i)) /\ Q (g * gs) s.m ==>
  Q (g * gs + gs) (phases (kstep env) k gs g k s).m /\
  (!u. u < g * gs \/ g * gs + gs <= u ==> (phases (kstep env) k gs g k s).ls u = s.ls u)
Proof
  strip_tac >> `1 <= k` by (qspec_then `kern.body` mp_tac srank_pos >> decide_tac) >> Cases_on `k` >> fs[] >>
  `~group_done (kstep env) gs g s`
    by (simp[group_done_def] >> qexists_tac `0` >> simp[] >>
        qpat_x_assum `!i. i < gs ==> s.ls _ = _` (qspec_then `0` mp_tac) >> simp[] >> strip_tac >>
        `(s.ls (g * gs)).cont = [Run kern.body]` by fs[init_thread_def] >>
        qspecl_then [`s.ls (g * gs)`, `kern.body`, `[]`] mp_tac (Q.GENL [`th`, `b`, `c`] run_kstep) >> simp[]) >>
  qspecl_then [`gs`, `g * gs`, `s`] mp_tac (Q.INST [`k` |-> `SUC n`] sweep_seq) >> simp[] >> strip_tac >>
  simp[phases_def] >>
  `group_done (kstep env) gs g (sweep (kstep env) (SUC n) (g * gs) gs s)` by (simp[group_done_def] >> metis_tac[done_kstep]) >>
  Cases_on `n` >> fs[phases_def] >> metis_tac[]
QED

Theorem groups_seq:
  !r g s. runs env kern N Q /\ barrier_free kern.body /\ srank env kern.body <= k /\ 0 < gs /\ (g + r) * gs <= N /\
          (!u. g * gs <= u /\ u < N ==> s.ls u = init_thread kern u) /\ Q (g * gs) s.m ==>
          Q ((g + r) * gs) (groups (kstep env) k gs g r s).m
Proof
  Induct >> simp[groups_def] >> rpt gen_tac >> strip_tac >>
  qspecl_then [`g`, `s`] mp_tac (Q.GENL [`g`, `s`] phases_seq) >>
  impl_tac >- (fs[RIGHT_ADD_DISTRIB, MULT_CLAUSES, ADD1] >> rw[] >> first_x_assum irule >> decide_tac) >> strip_tac >>
  first_x_assum (qspecl_then [`g + 1`, `phases (kstep env) k gs g k s`] mp_tac) >>
  impl_tac >- (fs[RIGHT_ADD_DISTRIB, MULT_CLAUSES, ADD1] >> rw[] >>
               `(phases (kstep env) k gs g k s).ls u = s.ls u` by (first_x_assum irule >> decide_tac) >> simp[]) >>
  simp[ADD1]
QED

(* A barrier-free dispatch leaves the memory its threads leave run one after another, each to its end. *)
Theorem barrier_free_dispatch:
  env = denv kern bufs handles bounds ngroups gs /\ barrier_free kern.body /\ 0 < gs /\
  runs env kern (ngroups * gs) Q /\ Q 0 (buf_mem bufs) ==>
  ?m. Q (ngroups * gs) m /\ dispatch kern bufs handles bounds ngroups gs = write_back m bufs
Proof
  strip_tac >> drule dispatch_sweep >> disch_then SUBST1_TAC >>
  qexists_tac `(groups (kstep env) (dispatch_fuel env kern) gs 0 ngroups (init_sys kern bufs)).m` >> simp[] >>
  Cases_on `ngroups = 0` >- simp[groups_def, init_sys_def] >>
  `srank env kern.body <= dispatch_fuel env kern`
    by (simp[dispatch_fuel_def] >> rw[denv_def] >>
        `1 <= ngroups * gs` by (Cases_on `ngroups` >> Cases_on `gs` >> fs[MULT_CLAUSES]) >>
        `1 * srank env kern.body <= ngroups * gs * srank env kern.body` by (irule LESS_MONO_MULT2 >> simp[]) >> fs[]) >>
  qspecl_then [`ngroups`, `0`, `init_sys kern bufs`] mp_tac (Q.INST [`k` |-> `dispatch_fuel env kern`, `N` |-> `ngroups * gs`] groups_seq) >>
  simp[init_sys_def]
QED
