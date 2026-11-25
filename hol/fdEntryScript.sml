(* fahrdraw's entry points: core/fd.pnk's fd_pk_check, fd_pk_begin and fd_pk_emit, the export funs src/fahrdraw.c calls, each call its
   core function and store the answer in the control block, and do nothing else. With fdCore's theorems, what the C side reads back
   after a call is the specification's. *)
Theory fdEntry
Ancestors
  panSem panLang fdCoreProg fdCore fdEmit fdSpec
Libs
  preamble wordsLib gpuTacsLib

val entry_lookup = prove(``core_in c ==>
  FLOOKUP c «check» = SOME ([(«k», One)], check_body, One) /\
  FLOOKUP c «begin» = SOME ([(«k», One)], begin_body, One) /\
  FLOOKUP c «emit» = SOME ([(«k», One)], emit_body, One)``,
  rw[core_in_def] >> first_x_assum irule >> simp[core_code_def]);
val call_k = prove(``FLOOKUP t.code f = SOME ([(«k», One)], body, One) /\ FLOOKUP t.locals «k» = SOME (ValWord k) /\ t.clock <> 0 /\
   evaluate (body, dec_clock t with locals := FEMPTY |+ («k», ValWord k)) = (SOME (Return (ValWord r)), st) ==>
   evaluate (DecCall rt One f [Var Local «k»] p1, t) =
     (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord r) (st with locals := t.locals)))``,
  strip_tac >> drule evaluate_clock >> strip_tac >>
  simp[Once evaluate_def, lookup_code_def, OPT_MMAP_def, shape_of_def, FUPDATE_LIST_THM, eval_def] >>
  fs[fix_clock_def, dec_clock_def] >>
  `st with clock := st.clock = st` by simp[state_component_equality] >> simp[]);
val ess = run_ss @ [eval_def, mem_store_def, mem_stores_def, flatten_def, set_var_def, dec_clock_def];
val pk_check = prove(``s.locals = FEMPTY |+ («k», ValWord k) /\ core_in s.code /\ ctl s k b (LENGTH wl) ilen /\ k + 16w IN s.memaddrs /\
   wcells s b wl /\ LENGTH wl < 2 ** 58 /\ ilen < 18446744073709551616 /\ 3 * LENGTH wl + 1 < s.clock ==>
   ?ck M'. evaluate (fd_pk_check_body, s) = (SOME (Return (ValWord 0w)), s with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
     case decode wl of
       NONE => ?r. r <> 0w /\ M' = (k + 16w =+ Word r) s.memory
     | SOME (w, h, cs) =>
         if srcs_ok ilen cs then
           M' = (k + 16w =+ Word 0w) ((k + 40w =+ Word (n2w (LENGTH cs))) ((k + 32w =+ Word (n2w h)) ((k + 24w =+ Word (n2w w)) s.memory)))
         else ?r. r <> 0w /\ M' = (k + 16w =+ Word r) s.memory``,
  strip_tac >> qspec_then `dec_clock s with locals := FEMPTY |+ («k», ValWord k)` mp_tac (Q.GEN `s` check_correct) >>
  impl_tac >- fs[dec_clock_def, ctl_def, wcells_def] >> strip_tac >>
  drule entry_lookup >> strip_tac >>
  `FLOOKUP s.locals «k» = SOME (ValWord k) /\ s.clock <> 0` by fs[FLOOKUP_UPDATE] >>
  drule_all call_k >> strip_tac >>
  simp[fd_pk_check_body_def, Once evaluate_def] >> simp[] >> rpt (CHANGED_TAC (fs (ess @ [dec_clock_def])) ORELSE IF_CASES_TAC) >>
  Cases_on `decode wl` >> fs[] >> TRY (PairCases_on `x`) >> fs[] >> TRY (Cases_on `srcs_ok ilen x2`) >> fs[state_component_equality, ctl_def, APPLY_UPDATE_THM] >> metis_tac[]);
(* begin: the answer at k + 32w *)
val pk_begin = prove(``s.locals = FEMPTY |+ («k», ValWord k) /\ core_in s.code /\ s.clock <> 0 /\ k + 32w IN s.memaddrs /\
   k IN s.memaddrs /\ k + 8w IN s.memaddrs /\ k + 16w IN s.memaddrs /\ k + 24w IN s.memaddrs /\ k + 40w IN s.memaddrs /\
   s.memory k = Word b /\ s.memory (k + 8w) = Word (n2w room) /\ s.memory (k + 16w) = Word (n2w w) /\ s.memory (k + 24w) = Word (n2w h) /\
   room < 2 ** 64 /\ w < 2 ** 64 /\ h < 2 ** 64 /\ (5 <= room ==> !q. q < 5 ==> b + n2w (8 * q) IN s.memaddrs) ==>
   ?r ck M'. evaluate (fd_pk_begin_body, s) = (SOME (Return (ValWord 0w)), s with <|locals := FEMPTY; clock := ck; memory := (k + 32w =+ Word r) M'|>) /\
     if 0 < w /\ w <= 2048 /\ 0 < h /\ h <= 2048 /\ 5 <= room then
       r = 0w /\ M' = (k + 40w =+ Word 5w) ((b + 32w =+ Word (n2w h)) ((b + 24w =+ Word (n2w w)) ((b + 16w =+ Word 0w)
                        ((b + 8w =+ Word 1w) ((b =+ Word 1465009222w) s.memory)))))
     else r <> 0w /\ M' = s.memory``,
  strip_tac >> qspec_then `dec_clock s with locals := FEMPTY |+ («k», ValWord k)` mp_tac (Q.GEN `s` begin_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >>
  drule entry_lookup >> strip_tac >>
  `FLOOKUP s.locals «k» = SOME (ValWord k)` by fs[FLOOKUP_UPDATE] >>
  drule_all call_k >> strip_tac >>
  simp[fd_pk_begin_body_def, Once evaluate_def] >> simp[] >> rpt (CHANGED_TAC (fs ess) ORELSE IF_CASES_TAC) >>
  fs[state_component_equality] >> metis_tac[]);
(* emit: the answer at k + 32w, cell k 4 *)
val emit_h = fst (dest_imp (concl emit_correct));
val emit_c = snd (dest_imp (concl emit_correct));
val emit_rest = case strip_conj (snd (strip_exists emit_c)) of (_ :: r) => list_mk_conj r | _ => raise Fail "shape";
val pk_emit_tm = mk_imp (mk_conj (emit_h, ``cell k 4 IN s.memaddrs /\ 21 < s.clock``),
  ``?r ck M'. evaluate (fd_pk_emit_body, s) = (SOME (Return (ValWord 0w)), s with <|locals := FEMPTY; clock := ck; memory := (cell k 4 =+ Word r) M'|>) /\ ^emit_rest``);
val pk_emit = prove(pk_emit_tm,
  strip_tac >> qspec_then `dec_clock s with locals := FEMPTY |+ («k», ValWord k)` mp_tac (Q.GEN `s` emit_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >>
  drule entry_lookup >> strip_tac >>
  `FLOOKUP s.locals «k» = SOME (ValWord k) /\ s.clock <> 0` by fs[FLOOKUP_UPDATE] >>
  drule_all call_k >> strip_tac >>
  `k + 32w = cell k 4` by simp[cell_def] >>
  simp[fd_pk_emit_body_def, Once evaluate_def] >> simp[] >> rpt (CHANGED_TAC (fs ess) ORELSE IF_CASES_TAC) >>
  fs[state_component_equality] >> metis_tac[]);

Theorem fd_pk_check_correct = pk_check;
Theorem fd_pk_begin_correct = pk_begin;
Theorem fd_pk_emit_correct = pk_emit;
