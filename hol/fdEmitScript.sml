(* fahrdraw's encoder, its emit: core/fd.pnk's emit appends a command's words to a buffer when they are valid and fit, copying them
   from the control block in a loop (copy_loop), and otherwise writes nothing (emit_correct). *)
Theory fdEmit
Ancestors
  panSem panLang fdCoreProg fdCore fdSpec fdRaster gpuMachine words
Libs
  preamble wordsLib gpuTacsLib blastLib

val flag = gpuTacsLib.flag;
val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val ev_core2 = LIST_CONJ (filter (fn th => not (gpuTacsLib.has_con "While" th orelse gpuTacsLib.has_con "DecCall" th orelse gpuTacsLib.has_con "Call" th)) (CONJUNCTS panSemTheory.evaluate_def));
val pss2 = ev_core2 :: tl run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val while_th = LIST_CONJ (filter (gpuTacsLib.has_con "While") (CONJUNCTS panSemTheory.evaluate_def));
fun is_while t = (let val (f, args) = strip_comb t in fst (dest_const f) = "While" andalso length args = 2 end) handle _ => false;
val cp_tm = find_term is_while (rhs (concl emit_body_def));

(* ---- emit: addresses as cells, then the stores ---- *)
val cell_def = Define `cell (b : word64) i = b + n2w (8 * i)`;
val cell_lit = LIST_CONJ (List.concat (map (fn c =>
  let val l = wordsSyntax.mk_wordii (8 * c, 64)
      val ci = numSyntax.term_of_int c
  in [prove(mk_eq(``cell b ^ci``, ``b + ^l``), simp[cell_def]),
      prove(mk_eq(``cell b i + ^l``, ``cell b (i + ^ci)``), rewrite_tac[cell_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB] >> EVAL_TAC)] end)
  (List.tabulate (20, fn i => i + 1))));
val cell_shl = prove(``b + (n2w u << 3) = cell b u``, rewrite_tac[cell_def, shl3]);
val cell_add = prove(``cell b i + n2w (8 * j) = cell b (i + j)``, rewrite_tac[cell_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB]);
val cell_inj = prove(``i < 2 ** 61 /\ j < 2 ** 61 ==> (cell b i = cell b j <=> i = j)``,
  strip_tac >> `8 * i < 18446744073709551616 /\ 8 * j < 18446744073709551616` by fs[] >> simp[cell_def, WORD_EQ_ADD_LCANCEL]);
val neg_sub = prove(``b <= a /\ a < 2 ** 64 ==> (-1w * n2w b + n2w a : word64) = n2w (a - b) /\ (n2w a + -1w * n2w b : word64) = n2w (a - b)``,
  strip_tac >> `n2w a + -1w * n2w b = (n2w (a - b) : word64)` by
    (rewrite_tac[GSYM WORD_NEG_MUL, GSYM word_sub_def] >> simp[n2w_sub]) >> metis_tac[WORD_ADD_COMM]);
val cell_0 = prove(``cell b 0 = b``, simp[cell_def]);
val cell_48 = prove(``k + 48w + n2w (8 * q) = cell k (q + 6)``,
  rewrite_tac[cell_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB] >> simp[]);
val cell_eq16 = prove(``i < 2 ** 61 ==> (cell b i = b + 16w <=> i = 2)``,
  strip_tac >> `b + 16w = cell b 2` by simp[cell_def] >> simp[cell_inj]);

(* The memory the copy leaves: words j .. zz - 1 of ws written to cells u + j .. u + zz - 1 of b. *)
val cpy_def = tDefine "cpy" `cpy b u (ws : word32 list) j zz (m : word64 -> 64 word_lab) =
  if j < zz then cpy b u ws (j + 1) zz ((cell b (u + j) =+ Word (w2w (EL j ws))) m) else m`
  (WF_REL_TAC `measure (\(b, u, ws, j, zz, m). zz - j)`);
val cpy_out = prove(``!n j m. j + n = zz /\ (!i. j <= i /\ i < zz ==> x <> cell b (u + i)) ==> cpy b u ws j zz m x = m x``,
  Induct >> rpt strip_tac >> once_rewrite_tac [cpy_def] >> rw[] >> fs[] >>
  first_x_assum (qspecl_then [`j + 1`, `(cell b (u + j) =+ Word (w2w (EL j ws))) m`] mp_tac) >> simp[combinTheory.APPLY_UPDATE_THM] >>
  disch_then irule >> rpt strip_tac >> first_x_assum irule >> decide_tac);
val cpy_in = prove(``!n j m. j + n = zz /\ j <= q /\ q < zz /\ u + zz < 2305843009213693952 ==> cpy b u ws j zz m (cell b (u + q)) = Word (w2w (EL q ws))``,
  Induct >- (rpt strip_tac >> `F` by decide_tac) >>
  rpt strip_tac >> `j < zz` by decide_tac >> once_rewrite_tac [cpy_def] >> asm_rewrite_tac [] >>
  Cases_on `q = j`
  >- (qpat_x_assum `q = j` SUBST_ALL_TAC >>
      qspecl_then [`n`, `j + 1`, `(cell b (u + j) =+ Word (w2w (EL j ws))) m`] mp_tac (Q.INST [`x` |-> `cell b (u + j)`] cpy_out) >>
      impl_tac >- (conj_tac >- fs[arithmeticTheory.ADD1] >> rpt strip_tac >> `u + j < 2305843009213693952 /\ u + i < 2305843009213693952` by fs[] >>
                   qpat_x_assum `cell _ _ = _` mp_tac >> fs[cell_inj]) >>
      simp[combinTheory.APPLY_UPDATE_THM]) >>
  first_x_assum irule >> decide_tac);

val cell_j48 = prove(``k + n2w (8 * j + 48) = cell k (j + 6)``, simp[cell_def, LEFT_ADD_DISTRIB]);

(* The loop: words j .. zz - 1 copied from the control block's cells 6 + j .. to the buffer's cells u + j .. *)
val copy_loop = prove(``!n t j. FLOOKUP t.locals «j» = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals «z» = SOME (ValWord (n2w zz)) /\
   FLOOKUP t.locals «d» = SOME (ValWord (cell b u)) /\ FLOOKUP t.locals «k» = SOME (ValWord k) /\ j + n = zz /\ zz <= 15 /\
   (!i. i < 15 ==> cell k (6 + i) IN t.memaddrs /\ t.memory (cell k (6 + i)) = Word (w2w (EL i ws))) /\
   (!i. i < zz ==> cell b (u + i) IN t.memaddrs) /\ (!i i'. i < 15 /\ i' < zz ==> cell b (u + i') <> cell k (6 + i)) /\
   u + zz < 2 ** 58 /\ n < t.clock ==>
   ?ck. evaluate (^cp_tm, t) = (NONE, t with <|locals := t.locals |+ («j», ValWord (n2w zz)); clock := ck; memory := cpy b u ws j zz t.memory|>)``,
  Induct
  >- (rpt strip_tac >> `j = zz` by decide_tac >> rpt BasicProvers.VAR_EQ_TAC >> qexists_tac `t.clock` >>
      once_rewrite_tac [while_th] >> once_rewrite_tac [cpy_def] >> simp[] >>
      fs (pss2 @ [lo_n2w, asmTheory.word_cmp_def]) >>
      simp[panSemTheory.state_component_equality, FUPDATE_ELIM] >> simp[finite_mapTheory.fmap_eq_flookup, FLOOKUP_UPDATE] >> rw[] >> fs[]) >>
  rpt strip_tac >> `j < zz /\ j < 18446744073709551616 /\ zz < 18446744073709551616` by fs[] >>
  `cell k (6 + j) IN t.memaddrs /\ t.memory (cell k (6 + j)) = Word (w2w (EL j ws))` by fs[] >>
  `cell b (u + j) IN t.memaddrs` by fs[] >>
  `k + (48w + n2w (8 * j)) = cell k (6 + j) /\ cell b u + n2w (8 * j) = cell b (u + j)` by
     (simp[cell_def, wordsTheory.word_add_n2w, LEFT_ADD_DISTRIB] >> simp[GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  once_rewrite_tac [while_th] >>
  fs (pss2 @ [lo_n2w, asmTheory.word_cmp_def, shl3, mem_store_def, mem_stores_def, flatten_def, wordsTheory.word_add_n2w, FLOOKUP_UPDATE, panSemTheory.dec_clock_def, cell_j48]) >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, T1)` >>
  first_x_assum (qspecl_then [`T1`, `j + 1`] mp_tac) >> impl_tac
  >- (simp[Abbr `T1`, FLOOKUP_UPDATE, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> fs[] >> rw[] >> fs[] >> metis_tac[]) >>
  strip_tac >> qexists_tac `ck` >> simp[] >>
  `cpy b u ws j zz t.memory = cpy b u ws (j + 1) zz ((cell b (u + j) =+ Word (w2w (EL j ws))) t.memory)` by
     (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [cpy_def])) >> simp[]) >>
  simp[Abbr `T1`, panSemTheory.state_component_equality, FUPDATE_EQ]);

Theorem copy_loop = copy_loop;

(* ---- emit: the checks, then the copy loop, then the count ---- *)
val cpy_far = prove(``!z m x. 0 < z /\ (!i. 1 <= i /\ i < z ==> x <> cell b (u + i)) ==> cpy b u ws 1 z m x = m x``,
  rpt strip_tac >> qspecl_then [`z - 1`, `1`, `m`] mp_tac (Q.INST [`zz` |-> `z`] cpy_out) >> impl_tac >- (conj_tac >- fs[] >> rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[]) >> simp[]);
val cpy_near = prove(``!z m q. 1 <= q /\ q < z /\ u + z < 2305843009213693952 ==> cpy b u ws 1 z m (cell b (u + q)) = Word (w2w (EL q ws))``,
  rpt strip_tac >> qspecl_then [`z - 1`, `1`, `m`] mp_tac (Q.INST [`zz` |-> `z`] cpy_in) >> impl_tac >- fs[] >> simp[]);
fun is_call t = (let val (f, args) = strip_comb t
                   val (c, _) = pairSyntax.dest_pair (hd args)
                   val n = fst (dest_const (fst (strip_comb c)))
               in fst (dest_const f) = "evaluate" andalso (n = "DecCall" orelse n = "Call") end) handle _ => false;
fun call_tac2 lems extra (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (gpuTacsLib.inst_call asl extra tm) lems) (find_terms is_call w)
  in (mp_tac th >> impl_tac >- (fs (extra @ run_ss) >> TRY (rpt conj_tac >> decide_tac)) >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac side >> once_rewrite_tac [eqn] end) th0)) g end;
val call_cmd_ok_g = Q.GENL [`t`, `b`, `p`, `wl`] (Q.INST [`ilen` |-> `4294967295`] call_cmd_ok);
val emit_tm = ``s.locals = FEMPTY |+ («k», ValWord k) /\ core_in s.code /\
   cell k 0 IN s.memaddrs /\ cell k 1 IN s.memaddrs /\ cell k 5 IN s.memaddrs /\
   s.memory (cell k 0) = Word b /\ s.memory (cell k 1) = Word (n2w room) /\ s.memory (cell k 5) = Word (n2w (LENGTH wl)) /\
   (!j. j < 15 ==> cell k (6 + j) IN s.memaddrs /\ s.memory (cell k (6 + j)) = Word (w2w (EL j (oc :: args)))) /\ LENGTH args = 14 /\
   (!q. q < LENGTH wl ==> s.memory (cell b q) = Word (w2w (EL q wl))) /\ 5 <= LENGTH wl /\ w2n (EL 2 wl) + 1 < 2 ** 32 /\
   LENGTH wl <= room /\ room < 2 ** 58 /\ (!q. q < room ==> cell b q IN s.memaddrs) /\ (!q j. q < room /\ j < 21 ==> cell b q <> cell k j) /\ 20 < s.clock ==>
   ?r ck M'. evaluate (emit_body, s) = (SOME (Return (ValWord r)), s with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
     if 0 < csz (w2w oc) /\ cvalid 4294967295 oc args /\ LENGTH wl + csz (w2w oc) <= room then
       r = 0w /\
       (!q. q < LENGTH wl + csz (w2w oc) ==>
              M' (cell b q) = Word (w2w (EL q (LUPDATE (EL 2 wl + 1w) 2 wl ++ TAKE (csz (w2w oc)) (oc :: args))))) /\
       M' (cell k 5) = Word (n2w (LENGTH wl + csz (w2w oc))) /\
       (!x. x <> cell k 5 /\ (!q. q < room ==> x <> cell b q) ==> M' x = s.memory x)
     else r <> 0w /\ M' = s.memory``;
fun inst_room (g as (asl, w)) =
  let val qs = List.tabulate (15, fn j => ``LENGTH (wl : word32 list) + ^(numSyntax.term_of_int j)``)
      fun isq a = (let val (v, b) = dest_forall a val (h, _) = dest_imp b in fst (dest_var v) = "q" andalso
                     can (match_term ``(q:num) < room``) h end) handle _ => false
      val ds = filter isq asl
  in map_every (fn d => map_every (fn q => TRY (mp_tac (SPEC q (ASSUME d)) >> impl_tac >- decide_tac >> strip_tac)) qs) ds g end;
val ess = pss2 @ [cell_lit, cell_shl, cell_add, cell_0, dec_clock_def, csz_mod, mem_store_def, mem_stores_def, flatten_def, lo_n2w, ls_n2w, neg_sub];
fun okcall_tac (g as (asl, w)) =
  let val tm = find_term is_call w
      val st = snd (pairSyntax.dest_pair (rand tm))
      val th0 = ISPECL [st, ``k + 48w : word64``, ``0n``, ``(oc : word32) :: args``] call_cmd_ok_g
      val eqn = last (strip_conj (snd (strip_exists (snd (dest_imp (concl th0))))))
      val th = INST (fst (match_term (lhs eqn) tm)) th0
  in (mp_tac th >> impl_tac >- (fs[wcells_def, cell_48] >> fs (pss2 @ [cell_lit, csz_le]) >> rpt strip_tac >> fs[]) >>
      strip_tac >> pop_assum (fn th => once_rewrite_tac [th])) g end;

fun is_wev t = (let val (f, a) = strip_comb t in fst (dest_const f) = "evaluate" andalso is_while (fst (pairSyntax.dest_pair (hd a))) end) handle _ => false;
fun wstate w = snd (pairSyntax.dest_pair (rand (find_term is_wev w)));
fun loop_inst (g as (asl, w)) =
  let val S = wstate w
      val th = ISPECL [``csz (w2w (oc:word32)) - 1``, S, ``1n``]
                 (INST [``zz:num`` |-> ``csz (w2w (oc:word32))``, ``u:num`` |-> ``LENGTH (wl:word32 list)``, ``ws:word32 list`` |-> ``(oc:word32) :: args``, ``b':word64`` |-> ``b:word64``] copy_loop)
  in mp_tac th g end;
val emit_thm = prove(emit_tm,
  strip_tac >> simp[emit_body_def] >>
  qpat_assum `!j. j < 15 ==> _` (fn th => map_every (fn j => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC [QUOTE (Int.toString j)] th))) (List.tabulate (15, I))) >>
  qpat_assum `!q. q < LENGTH wl ==> _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `2` th))) >>
  qpat_assum `!q j. _ ==> cell b q <> cell k j` (fn th => map_every (fn j => assume_tac (Q.GEN `q` (SIMP_RULE (srw_ss()) [] (Q.SPECL [`q`, [QUOTE (Int.toString j)]] th)))) (List.tabulate (21, I))) >>
  fs[cell_lit, cell_0] >>
  Cases_on `csz (w2w oc) = 0` >- (rpt (CHANGED_TAC (fs ess) ORELSE IF_CASES_TAC ORELSE call_tac2 [call_csize] ess) >> fs[panSemTheory.state_component_equality]) >>
  rpt (CHANGED_TAC (fs ess) ORELSE call_tac2 [call_csize] ess) >> okcall_tac >> assume_tac (Q.INST [`v` |-> `w2w (oc:word32)`] csz_le) >> fs[] >>
  `w2w (EL 2 wl) + 1w = (w2w (EL 2 wl + 1w) : word64)` by (irule w2w_inc >> fs[]) >>
  `b + 16w IN s.memaddrs` by (qpat_x_assum `!q. q < room ==> cell b q IN _` (qspec_then `2` mp_tac) >> simp[cell_lit]) >>
  Cases_on `cvalid 4294967295 oc args /\ LENGTH wl + csz (w2w oc) <= room`
  >- (fs[] >> inst_room >> rpt (CHANGED_TAC (fs ess) ORELSE IF_CASES_TAC) >> TRY (fs[panSemTheory.state_component_equality] >> NO_TAC) >>
      loop_inst >> impl_tac >- (rpt conj_tac >> TRY (fs[FLOOKUP_UPDATE, cell_lit, cell_0, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >> fs[]) >>
      strip_tac >> pop_assum (fn th => once_rewrite_tac [th]) >>
      rpt (CHANGED_TAC (fs (ess @ [combinTheory.APPLY_UPDATE_THM])) ORELSE IF_CASES_TAC) >>
      qexists_tac `ck` >> simp[panSemTheory.state_component_equality] >>
      (`b + 16w = cell b 2 /\ k + 40w = cell k 5` by simp[cell_def] >>
  `LENGTH wl + csz (w2w oc) < 2305843009213693952 /\ LENGTH wl + csz (w2w oc) <= room` by fs[] >>
  qabbrev_tac `Z = csz (w2w oc)` >> qabbrev_tac `L = LENGTH wl` >>
  qabbrev_tac `M0 = (cell b L =+ Word (w2w oc)) s.memory`) >>
      (`!x. (!i. 1 <= i /\ i < Z ==> x <> cell b (L + i)) ==> cpy b L (oc::args) 1 Z M0 x = M0 x` by (rpt strip_tac >> irule cpy_far >> fs[]) >>
  `!q. 1 <= q /\ q < Z ==> cpy b L (oc::args) 1 Z M0 (cell b (L + q)) = Word (w2w (EL q (oc::args)))` by (rpt strip_tac >> irule cpy_near >> fs[])) >>
      (`!q. q < L + Z ==> q < room /\ q < 2305843009213693952` by fs[]) >>
      (`!q. q < L + Z ==> cell b q <> cell k 5` by (rpt strip_tac >> `q < room` by fs[] >> metis_tac[])) >>
      (`!i. 1 <= i /\ i < Z ==> cell b 2 <> cell b (L + i)` by (rpt strip_tac >> `L + i < 2305843009213693952` by fs[] >> fs[cell_inj])) >>
      (`cell b 2 <> cell b L` by (`L < 2305843009213693952` by fs[] >> fs[cell_inj])) >>
      (`cpy b L (oc::args) 1 Z M0 (cell b 2) = Word (w2w (EL 2 wl))` by (fs[] >> simp[Abbr `M0`, combinTheory.APPLY_UPDATE_THM])) >>
      (`M0 (cell b 2) = Word (w2w (EL 2 wl))` by (simp[Abbr `M0`, combinTheory.APPLY_UPDATE_THM] >> fs[])) >>
      fs[] >> qunabbrev_tac `L` >> rpt conj_tac
      >| [(rpt strip_tac >> `q < room /\ q < 2305843009213693952` by fs[] >> `cell b q <> cell k 5` by fs[] >>
  Cases_on `q < LENGTH wl`
  >- (`q <> LENGTH wl /\ !i. 1 <= i /\ i < Z ==> cell b q <> cell b (LENGTH wl + i)` by (rw[] >> `LENGTH wl + i < 2305843009213693952` by fs[] >> fs[cell_inj]) >>
      `cell b q <> cell b (LENGTH wl) /\ (cell b q = cell b 2 <=> q = 2)` by (`LENGTH wl < 2305843009213693952` by fs[] >> fs[cell_inj]) >>
      fs[combinTheory.APPLY_UPDATE_THM, Abbr `M0`, rich_listTheory.EL_APPEND1, EL_LUPDATE] >> rw[] >> fs[]) >>
  Cases_on `q = LENGTH wl`
  >- (`!i. 1 <= i /\ i < Z ==> cell b (LENGTH wl) <> cell b (LENGTH wl + i)` by (rw[] >> `LENGTH wl + i < 2305843009213693952` by fs[] >> fs[cell_inj]) >>
      `cell b (LENGTH wl) <> cell b 2` by fs[] >>
      fs[combinTheory.APPLY_UPDATE_THM, Abbr `M0`, rich_listTheory.EL_APPEND2]) >>
  `?i. q = LENGTH wl + i /\ 1 <= i /\ i < Z` by (qexists_tac `q - LENGTH wl` >> fs[]) >>
  rpt BasicProvers.VAR_EQ_TAC >> `cell b (LENGTH wl + i) <> cell b 2` by metis_tac[] >>
  fs[combinTheory.APPLY_UPDATE_THM, rich_listTheory.EL_APPEND2] >>
  Cases_on `i` >> fs[EL_TAKE]),
          (simp[word_add_n2w]),
          (rpt strip_tac >>
  `2 < room /\ LENGTH wl < room /\ !i. i < Z ==> LENGTH wl + i < room` by fs[] >>
  `x <> cell b 2 /\ x <> cell b (LENGTH wl)` by metis_tac[] >>
  `!i. 1 <= i /\ i < Z ==> x <> cell b (LENGTH wl + i)` by metis_tac[] >>
  fs[combinTheory.APPLY_UPDATE_THM, Abbr `M0`])])
  >> fs[] >> rpt (CHANGED_TAC (fs ess) ORELSE IF_CASES_TAC) >> fs[panSemTheory.state_component_equality]);

Theorem emit_correct = emit_thm;
