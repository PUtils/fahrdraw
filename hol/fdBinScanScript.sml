(* fahrdraw's binner, one tile: the loop of core/bins.pnk's bins over the commands, for the tile of pixels lx <= x < lx + ts,
   ly <= y < ly + ts, appends to the bins the cells of the commands that can touch it (sel), or answers 9 when they do not fit
   (scan_loop), one command a turn (scan_iter). *)
Theory fdBinScan
Ancestors
  panSem panLang fdCoreProg fdBinsProg fdCore fdEmit fdSpec fdRaster fdTile fdBins fdBinTch list rich_list arithmetic
Libs
  preamble wordsLib gpuTacsLib blastLib

     arithmeticTheory listTheory rich_listTheory fdSpecTheory fdRasterTheory fdTileTheory fdBinsTheory fdBinTchTheory;
val flag = gpuTacsLib.flag;
val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val ev_core2 = LIST_CONJ (filter (fn th => not (gpuTacsLib.has_con "While" th orelse gpuTacsLib.has_con "DecCall" th orelse gpuTacsLib.has_con "Call" th)) (CONJUNCTS panSemTheory.evaluate_def));
val pss2 = ev_core2 :: tl run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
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
fun is_while t = (let val (f, args) = strip_comb t in fst (dest_const f) = "While" andalso length args = 2 end) handle _ => false;
val lo64 = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val ls64 = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <=+ (n2w b : word64) <=> a <= b)``, simp[wordsTheory.word_ls_n2w]);
val shl3 = prove(``(n2w p << 3) = (n2w (8 * p) : word64)``, rewrite_tac[wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >> simp[]);
val cell_shl = prove(``b + (n2w u << 3) = cell b u``, rewrite_tac[cell_def, shl3]);
val cell_inj = prove(``i < 2 ** 61 /\ j < 2 ** 61 ==> (cell b i = cell b j <=> i = j)``,
  strip_tac >> `8 * i < 18446744073709551616 /\ 8 * j < 18446744073709551616` by fs[] >> simp[cell_def, wordsTheory.WORD_EQ_ADD_LCANCEL]);
val core_lookup = prove(``core_in c ==> FLOOKUP c «csize» = SOME ([(«op», One)], csize_body, One)``,
  rw[core_in_def] >> first_x_assum irule >> simp[core_code_def]);
val call_csize = prove(``core_in t.code /\ eval t e = SOME (ValWord v) /\ t.clock <> 0 ==>
  evaluate (DecCall rt One «csize» [e] p1, t) =
    (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (n2w (csz v))) (t with clock := t.clock - 1)))``,
  strip_tac >> drule core_lookup >> strip_tac >>
  simp[Once panSemTheory.evaluate_def, lookup_code_def, shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («op», ValWord v)`, `v`] mp_tac (Q.GENL [`s`, `v`] csize_correct) >>
  simp[FLOOKUP_UPDATE] >> disch_then kall_tac >>
  simp[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; clock := t.clock - 1|> = t with clock := t.clock - 1` by simp[panSemTheory.state_component_equality] >>
  simp[]);
val csz_enc = prove(``cmd_ok c ==> csz (w2w (HD (enc c))) = LENGTH (enc c)``, Cases_on `c` >> simp[enc_def, csz_def] >> EVAL_TAC);
val wrs_def = Define `wrs o' cur [] M = M /\ wrs o' cur (x :: xs) M = wrs o' (cur + 1) xs ((cell o' cur =+ Word (n2w x)) M)`;

val call_tch = prove(``bins_in t.code /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord (w2w (HD (enc c)))) /\
   eval t e3 = SOME (ValWord (n2w lx)) /\ eval t e4 = SOME (ValWord (n2w hx)) /\ eval t e5 = SOME (ValWord (n2w ly)) /\
   eval t e6 = SOME (ValWord (n2w hy)) /\ cmd_ok c /\
   (!j. j < LENGTH (enc c) ==> a + n2w (8 * j) IN t.memaddrs /\ t.memory (a + n2w (8 * j)) = Word (w2w (EL j (enc c)))) /\
   1 <= hx /\ 1 <= hy /\ hx < 4294967296 /\ hy < 4294967296 /\ lx < 4294967296 /\ ly < 4294967296 /\ 5 < t.clock ==>
   ?ck. t.clock - 5 <= ck /\
   evaluate (DecCall rt One «tch» [e1; e2; e3; e4; e5; e6] p1, t) =
     (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord (if ptouch lx hx ly hy c then 1w else 0w)) (t with clock := ck)))``,
  strip_tac >> drule bins_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord a) |+ («op», ValWord (w2w (HD (enc c)))) |+ («lx», ValWord (n2w lx)) |+
      («hx», ValWord (n2w hx)) |+ («ly», ValWord (n2w ly)) |+ («hy», ValWord (n2w hy))`] mp_tac (Q.GEN `s` tch_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexists_tac `ck` >>
  `ck <= t.clock - 1` by (imp_res_tac panSemTheory.evaluate_clock >> fs[dec_clock_def]) >>
  conj_tac >- fs[dec_clock_def] >>
  simp[Once panSemTheory.evaluate_def, lookup_code_def, shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM] >>
  fs[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; clock := ck|> = t with clock := ck` by simp[panSemTheory.state_component_equality] >>
  simp[] >> rw[] >> fs[]);

val scan_tm = find_term (fn t => is_while t andalso can (find_term (can (match_term ``Var Local «i»``))) (rand (rator t))) (rhs (concl bins_body_def));
val sel_def = Define `sel lx hx ly hy pc cs = MAP FST (FILTER (\(q:num, c). ptouch lx hx ly hy c) (ZIP (offs pc cs, cs)))`;
val sel_cons = prove(``sel lx hx ly hy pc (c :: cs) = (if ptouch lx hx ly hy c then [pc] else []) ++ sel lx hx ly hy (pc + LENGTH (enc c)) cs``,
  rw[sel_def, offs_def]);
val cell_add = prove(``cell b i + n2w (8 * j) = cell b (i + j)``,
  rewrite_tac[cell_def, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, LEFT_ADD_DISTRIB]);

val scan_body = rand scan_tm;
val iter_hyps = ``core_in t.code /\ bins_in t.code /\ wcells t b wl /\ cmd_ok h /\ pc + LENGTH (enc h) <= LENGTH wl /\
  (!j. j < LENGTH (enc h) ==> EL (pc + j) wl = EL j (enc h)) /\ i < 4294967296 /\
  LENGTH wl < 4294967296 /\ room < 2 ** 58 /\ cur <= room /\ 1 <= ts /\ lx + ts < 4294967296 /\ ly + ts < 4294967296 /\
  (!q. q < room ==> cell o' q IN t.memaddrs) /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «pc» = SOME (ValWord (n2w pc)) /\
  FLOOKUP t.locals «i» = SOME (ValWord (n2w i)) /\
  FLOOKUP t.locals «cur» = SOME (ValWord (n2w cur)) /\ FLOOKUP t.locals «room» = SOME (ValWord (n2w room)) /\
  FLOOKUP t.locals «o» = SOME (ValWord o') /\ FLOOKUP t.locals «lx» = SOME (ValWord (n2w lx)) /\
  FLOOKUP t.locals «ly» = SOME (ValWord (n2w ly)) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «hit» = NONE /\
  7 < t.clock``;

val scan_iter = prove(``^iter_hyps ==>
  ?ck lc. t.clock - 7 <= ck /\
    if ptouch lx (lx + ts) ly (ly + ts) h then
      if cur < room then
        evaluate (^scan_body, t) = (NONE, t with <|locals := lc; clock := ck; memory := (cell o' cur =+ Word (n2w pc)) t.memory|>) /\
        FLOOKUP lc «cur» = SOME (ValWord (n2w (cur + 1))) /\ FLOOKUP lc «pc» = SOME (ValWord (n2w (pc + LENGTH (enc h)))) /\
        FLOOKUP lc «i» = SOME (ValWord (n2w (i + 1))) /\ !x. x <> «cur» /\ x <> «pc» /\ x <> «i» ==> FLOOKUP lc x = FLOOKUP t.locals x
      else evaluate (^scan_body, t) = (SOME (Return (ValWord 9w)), t with <|locals := FEMPTY; clock := ck|>)
    else
      evaluate (^scan_body, t) = (NONE, t with <|locals := lc; clock := ck|>) /\
      FLOOKUP lc «pc» = SOME (ValWord (n2w (pc + LENGTH (enc h)))) /\
      FLOOKUP lc «i» = SOME (ValWord (n2w (i + 1))) /\ !x. x <> «pc» /\ x <> «i» ==> FLOOKUP lc x = FLOOKUP t.locals x``,
  strip_tac >>
  `0 < LENGTH (enc h) /\ LENGTH (enc h) <= 15` by (Cases_on `h` >> simp[enc_def]) >>
  `pc < LENGTH wl /\ pc < 4294967296 /\ cur < 2 ** 64 /\ room < 2 ** 64` by fs[] >>
  `!j. j < LENGTH (enc h) ==> cell b pc + n2w (8 * j) IN t.memaddrs /\ t.memory (cell b pc + n2w (8 * j)) = Word (w2w (EL j (enc h)))` by
     (rpt gen_tac >> strip_tac >> rewrite_tac[cell_add, cell_def] >>
      qpat_assum `wcells _ _ _` (mp_tac o Q.SPEC `pc + j` o REWRITE_RULE [wcells_def]) >> impl_tac >- decide_tac >>
      strip_tac >> fs[]) >>
  `t.memory (cell b pc) = Word (w2w (HD (enc h))) /\ cell b pc IN t.memaddrs` by
     (qpat_assum `!j. j < LENGTH (enc h) ==> cell b pc + _ IN _ /\ _` (qspec_then `0` mp_tac) >> impl_tac >- fs[] >>
      `cell b pc + n2w (8 * 0) = cell b pc` by simp[] >> pop_assum SUBST1_TAC >> simp[EL]) >>
  Cases_on `ptouch lx (lx + ts) ly (ly + ts) h` >> Cases_on `cur < room` >> fs[] >>
  TRY (`cell o' cur IN t.memaddrs` by fs[]) >>
  rpt (CHANGED_TAC (fs (pss2 @ [lo64, ls64, cell_shl, wordsTheory.word_add_n2w, dec_clock_def, csz_enc, mem_store_def, mem_stores_def, flatten_def])) ORELSE IF_CASES_TAC ORELSE
       call_tac2 [call_csize, call_tch] (pss2 @ [cell_shl, wordsTheory.word_add_n2w, dec_clock_def, csz_enc])) >>
  simp[panSemTheory.state_component_equality, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> rw[] >> fs[] >> TRY decide_tac);

val while_th = LIST_CONJ (filter (gpuTacsLib.has_con "While") (CONJUNCTS panSemTheory.evaluate_def));

val scan_loop = prove(``!rest t pc i cur.
  core_in t.code /\ bins_in t.code /\ wcells t b wl /\ cmds_at wl pc rest /\ i + LENGTH rest = cnt /\ cnt < 4294967296 /\
  LENGTH wl < 4294967296 /\ room < 2 ** 58 /\ cur <= room /\ 1 <= ts /\ lx + ts < 4294967296 /\ ly + ts < 4294967296 /\
  (!q. q < room ==> cell o' q IN t.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «count» = SOME (ValWord (n2w cnt)) /\
  FLOOKUP t.locals «pc» = SOME (ValWord (n2w pc)) /\ FLOOKUP t.locals «i» = SOME (ValWord (n2w i)) /\
  FLOOKUP t.locals «cur» = SOME (ValWord (n2w cur)) /\ FLOOKUP t.locals «room» = SOME (ValWord (n2w room)) /\
  FLOOKUP t.locals «o» = SOME (ValWord o') /\ FLOOKUP t.locals «lx» = SOME (ValWord (n2w lx)) /\
  FLOOKUP t.locals «ly» = SOME (ValWord (n2w ly)) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «hit» = NONE /\
  8 * LENGTH rest < t.clock ==>
  ?ck lc M'.
    if cur + LENGTH (sel lx (lx + ts) ly (ly + ts) pc rest) <= room then
      t.clock - 8 * LENGTH rest <= ck /\
      evaluate (^scan_tm, t) = (NONE, t with <|locals := lc; clock := ck; memory := M'|>) /\
      M' = wrs o' cur (sel lx (lx + ts) ly (ly + ts) pc rest) t.memory /\
      FLOOKUP lc «cur» = SOME (ValWord (n2w (cur + LENGTH (sel lx (lx + ts) ly (ly + ts) pc rest)))) /\
      !x. x <> «cur» /\ x <> «pc» /\ x <> «i» ==> FLOOKUP lc x = FLOOKUP t.locals x
    else evaluate (^scan_tm, t) = (SOME (Return (ValWord 9w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
      !x. (!q. q < room ==> x <> cell o' q) ==> M' x = t.memory x``,
  Induct >-
  (rpt strip_tac >> simp[sel_def, offs_def, wrs_def] >> qexists_tac `t.clock` >> qexists_tac `t.locals` >>
  simp[Once panSemTheory.evaluate_def] >> fs (pss @ [lo64]) >> simp[panSemTheory.state_component_equality]) >>
  (rpt strip_tac >> fs[cmds_at_def] >> `i < cnt` by decide_tac >> `cnt < 2 ** 64 /\ i < 2 ** 64` by fs[] >>
  once_rewrite_tac [while_th] >> fs [panSemTheory.eval_def, asmTheory.word_cmp_def, lo64, flag] >>
  `!j. j < LENGTH (enc h) ==> EL (pc + j) wl = EL j (enc h)` by
     (rpt strip_tac >> qpat_x_assum `!i. i < LENGTH (enc h) ==> _` (qspec_then `j` mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`t` |-> `dec_clock t`] scan_iter) >> impl_tac >- (fs[dec_clock_def, wcells_def]) >>
  strip_tac >>
  `!m. dec_clock t with <|locals := lc; clock := ck|> = t with <|locals := lc; clock := ck|> /\
       dec_clock t with <|locals := lc; clock := ck; memory := m|> = t with <|locals := lc; clock := ck; memory := m|> /\
       dec_clock t with <|locals := FEMPTY; clock := ck|> = t with <|locals := FEMPTY; clock := ck|>` by simp[dec_clock_def, panSemTheory.state_component_equality] >>
  Cases_on `ptouch lx (lx + ts) ly (ly + ts) h` >> Cases_on `cur < room` >> fs[] >>
  imp_res_tac panSemTheory.evaluate_clock >> asm_rewrite_tac[] >> fs[fix_clock_def, dec_clock_def]
  >| [(qmatch_goalsub_abbrev_tac `evaluate (While _ _, T1)` >>
    first_x_assum (qspecl_then [`T1`, `pc + LENGTH (enc h)`, `i + 1`, `cur + 1`] mp_tac) >>
    impl_tac >- (simp[Abbr `T1`] >> fs[wcells_def, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> fs[] >> TRY decide_tac >> metis_tac[cell_def]) >>
    strip_tac >> qexistsl_tac [`ck'`, `lc'`, `M'`] >> qunabbrev_tac `T1` >>
    fs[sel_cons, wrs_def, ADD1, panSemTheory.state_component_equality] >> rw[] >> fs[combinTheory.APPLY_UPDATE_THM] >> TRY decide_tac >> rw[] >> fs[]), (qexistsl_tac [`ck`, `t.memory`] >> fs[sel_cons, panSemTheory.state_component_equality]), (qmatch_goalsub_abbrev_tac `evaluate (While _ _, T1)` >>
    first_x_assum (qspecl_then [`T1`, `pc + LENGTH (enc h)`, `i + 1`, `cur`] mp_tac) >>
    impl_tac >- (simp[Abbr `T1`] >> fs[wcells_def] >> rpt strip_tac >> fs[] >> TRY decide_tac >> metis_tac[cell_def]) >>
    strip_tac >> qexistsl_tac [`ck'`, `lc'`, `M'`] >> qunabbrev_tac `T1` >>
    fs[sel_cons, wrs_def, ADD1, panSemTheory.state_component_equality] >> rw[] >> fs[combinTheory.APPLY_UPDATE_THM] >> TRY decide_tac >> rw[] >> fs[]), (qmatch_goalsub_abbrev_tac `evaluate (While _ _, T1)` >>
    first_x_assum (qspecl_then [`T1`, `pc + LENGTH (enc h)`, `i + 1`, `cur`] mp_tac) >>
    impl_tac >- (simp[Abbr `T1`] >> fs[wcells_def] >> rpt strip_tac >> fs[] >> TRY decide_tac >> metis_tac[cell_def]) >>
    strip_tac >> qexistsl_tac [`ck'`, `lc'`, `M'`] >> qunabbrev_tac `T1` >>
    fs[sel_cons, wrs_def, ADD1, panSemTheory.state_component_equality] >> rw[] >> fs[combinTheory.APPLY_UPDATE_THM] >> TRY decide_tac >> rw[] >> fs[])]));


Theorem cell_shl = cell_shl;
Theorem cell_inj = cell_inj;
Theorem cell_add = cell_add;
Theorem call_csize = call_csize;
Theorem call_tch = call_tch;
Theorem csz_enc = csz_enc;
Theorem sel_cons = sel_cons;
Theorem scan_iter = scan_iter;
Theorem scan_loop = scan_loop;
