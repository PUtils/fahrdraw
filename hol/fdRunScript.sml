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
