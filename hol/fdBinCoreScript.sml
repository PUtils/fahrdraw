(* fahrdraw's binner, whole: core/bins.pnk's bins, run on a buffer emit wrote, writes the bins of the buffer for tiles ts pixels
   a side, exactly the words binsn (fdBins's bins, as numbers), and answers 0, or 9 when they do not fit in room cells, or 11 for a
   tile size not 1 to 2048 (bins_correct); fd_pk_bins, the entry point, stores that answer at k+40 (fd_pk_bins_correct). Whatever it answers, it writes no memory but
   the bins' room cells and the control block's answer cells. Built up
   from the tile scan (fdBinScan): a tile (col_iter), a row of tiles (col_loop), one row (row_iter), all rows (row_loop), and the
   tiles across and down (ceil_loop). *)
Theory fdBinCore
Ancestors
  panSem panLang panProps fdCoreProg fdBinsProg fdCore fdEmit fdSpec fdRaster fdTile fdBins fdBinTch fdBinScan list rich_list arithmetic
Libs
  preamble wordsLib gpuTacsLib blastLib

open preamble gpuTacsLib panSemTheory panLangTheory fdCoreProgTheory fdBinsProgTheory fdCoreTheory
     arithmeticTheory listTheory rich_listTheory fdSpecTheory fdRasterTheory fdTileTheory fdBinsTheory fdBinTchTheory fdBinScanTheory;
val flag = gpuTacsLib.flag;
val ev_core2 = LIST_CONJ (filter (fn th => not (gpuTacsLib.has_con "While" th orelse gpuTacsLib.has_con "DecCall" th orelse gpuTacsLib.has_con "Call" th)) (CONJUNCTS panSemTheory.evaluate_def));
val pss2 = ev_core2 :: tl run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val while_th = LIST_CONJ (filter (gpuTacsLib.has_con "While") (CONJUNCTS panSemTheory.evaluate_def));
fun is_while t = (let val (f, args) = strip_comb t in fst (dest_const f) = "While" andalso length args = 2 end) handle _ => false;
fun while_on v = find_term (fn t => is_while t andalso can (find_term (can (match_term v))) (rand (rator t))) (rhs (concl bins_body_def));
val scan_tm = while_on ``Var Local «i»``;
val col_tm = while_on ``Var Local «lx»``;
val row_tm = while_on ``Var Local «ly»``;
val tw_tm = find_term (fn t => is_while t andalso can (find_term (can (match_term ``Var Local «w»``))) (rand (rator t))
                                andalso can (find_term (can (match_term ``Var Local «acc»``))) (rand (rator t))) (rhs (concl bins_body_def));
val th_tm = find_term (fn t => is_while t andalso can (find_term (can (match_term ``Var Local «h»``))) (rand (rator t))
                                andalso can (find_term (can (match_term ``Var Local «acc»``))) (rand (rator t))) (rhs (concl bins_body_def));
val lo64 = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val ls64 = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <=+ (n2w b : word64) <=> a <= b)``, simp[wordsTheory.word_ls_n2w]);
val neg_sub = prove(``b <= a /\ a < 2 ** 64 ==> (-1w * n2w b + n2w a : word64) = n2w (a - b) /\ (n2w a + -1w * n2w b : word64) = n2w (a - b)``,
  strip_tac >> `n2w a + -1w * n2w b = (n2w (a - b) : word64)` by
    (rewrite_tac[GSYM wordsTheory.WORD_NEG_MUL, GSYM wordsTheory.word_sub_def] >> simp[wordsTheory.n2w_sub]) >> metis_tac[wordsTheory.WORD_ADD_COMM]);

val col_body = rand col_tm;
val col_iter = prove(``core_in t.code /\ bins_in t.code /\ wcells t b wl /\ cmds_at wl 5 cs /\ LENGTH cs = cnt /\ cnt < 4294967296 /\
  LENGTH wl < 4294967296 /\ room < 2 ** 58 /\ cur <= room /\ tt + 4 < cur /\ tt < 4294967296 /\ lg < 4294967296 /\
  1 <= ts /\ lx + ts < 4294967296 /\ ly + ts < 4294967296 /\
  (!q. q < room ==> cell o' q IN t.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «count» = SOME (ValWord (n2w cnt)) /\
  FLOOKUP t.locals «cur» = SOME (ValWord (n2w cur)) /\ FLOOKUP t.locals «room» = SOME (ValWord (n2w room)) /\
  FLOOKUP t.locals «o» = SOME (ValWord o') /\ FLOOKUP t.locals «lx» = SOME (ValWord (n2w lx)) /\
  FLOOKUP t.locals «ly» = SOME (ValWord (n2w ly)) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  FLOOKUP t.locals «t» = SOME (ValWord (n2w tt)) /\ FLOOKUP t.locals «longest» = SOME (ValWord (n2w lg)) /\
  FLOOKUP t.locals «start» = NONE /\ FLOOKUP t.locals «pc» = NONE /\ FLOOKUP t.locals «i» = NONE /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «hit» = NONE /\
  8 * cnt + 4 < t.clock ==>
  ?ck lc M'.
    if cur + LENGTH (sel lx (lx + ts) ly (ly + ts) 5 cs) <= room then
      t.clock - (8 * cnt + 4) <= ck /\
      evaluate (^col_body, t) = (NONE, t with <|locals := lc; clock := ck; memory := M'|>) /\
      M' = wrs o' cur (sel lx (lx + ts) ly (ly + ts) 5 cs) ((cell o' (tt + 4) =+ Word (n2w cur)) t.memory) /\
      FLOOKUP lc «cur» = SOME (ValWord (n2w (cur + LENGTH (sel lx (lx + ts) ly (ly + ts) 5 cs)))) /\
      FLOOKUP lc «t» = SOME (ValWord (n2w (tt + 1))) /\ FLOOKUP lc «lx» = SOME (ValWord (n2w (lx + ts))) /\
      FLOOKUP lc «longest» = SOME (ValWord (n2w (MAX lg (LENGTH (sel lx (lx + ts) ly (ly + ts) 5 cs))))) /\
      !x. x <> «cur» /\ x <> «t» /\ x <> «lx» /\ x <> «longest» ==> FLOOKUP lc x = FLOOKUP t.locals x
    else evaluate (^col_body, t) = (SOME (Return (ValWord 9w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
      !x. (!q. q < room ==> x <> cell o' q) ==> M' x = t.memory x``,
  (strip_tac >> `tt + 4 < room /\ cell o' (tt + 4) IN t.memaddrs` by fs[] >>
  rpt (CHANGED_TAC (fs (pss2 @ [lo64, ls64, cell_shl, wordsTheory.word_add_n2w, mem_store_def, mem_stores_def, flatten_def])))) >>> HEADGOAL
  (qmatch_goalsub_abbrev_tac `evaluate (While _ _, T2)` >>
  qspecl_then [`cs`, `T2`, `5`, `0`, `cur`] mp_tac scan_loop >>
  impl_tac >- (simp[Abbr `T2`, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> fs[wcells_def, combinTheory.APPLY_UPDATE_THM] >>
               rpt strip_tac >> fs[] >> TRY decide_tac >> metis_tac[cell_def]) >>
  strip_tac >> Cases_on `cur + LENGTH (sel lx (lx + ts) ly (ly + ts) 5 cs) <= room` >> fs[] >>
  qunabbrev_tac `T2` >> fs[] >>
  rpt (CHANGED_TAC (fs (pss2 @ [lo64, ls64, neg_sub, wordsTheory.word_add_n2w, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM])) ORELSE IF_CASES_TAC) >>
  simp[panSemTheory.state_component_equality, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> rw[] >> fs[MAX_DEF, combinTheory.APPLY_UPDATE_THM] >> TRY decide_tac >> rw[] >> fs[]));
val el_flat = prove(``!ls t j. t < LENGTH ls /\ j < LENGTH (EL t ls) ==> EL (SUM (MAP LENGTH (TAKE t ls)) + j) (FLAT ls) = EL j (EL t ls)``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[EL_APPEND1] >> strip_tac >>
  `LENGTH h + SUM (MAP LENGTH (TAKE n ls)) + j = (SUM (MAP LENGTH (TAKE n ls)) + j) + LENGTH h` by decide_tac >>
  pop_assum SUBST1_TAC >> `LENGTH h <= SUM (MAP LENGTH (TAKE n ls)) + j + LENGTH h` by decide_tac >>
  simp[EL_APPEND2] >> first_x_assum (qspecl_then [`n`, `j`] mp_tac) >> simp[]);
val sum_take_suc = prove(``!ls t. t < LENGTH ls ==> SUM (MAP LENGTH (TAKE (t + 1) ls)) = SUM (MAP LENGTH (TAKE t ls)) + LENGTH (EL t ls)``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[ADD1] >> strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> simp[ADD1]);
val sum_take_le = prove(``!ls t. SUM (MAP LENGTH (TAKE t ls)) <= LENGTH (FLAT ls)``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[] >> first_x_assum (qspec_then `n` mp_tac) >> simp[]);
val max_take_suc = prove(``!ls t. t < LENGTH ls ==> MAX_LIST (MAP LENGTH (TAKE (t + 1) ls)) = MAX (MAX_LIST (MAP LENGTH (TAKE t ls))) (LENGTH (EL t ls))``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[ADD1, MAX_LIST_def] >> strip_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[ADD1] >> simp[MAX_DEF] >> rw[] >> fs[MAX_DEF]);
val curk_def = Define `curk ts w h cs k = 5 + ntiles ts w * ntiles ts h + SUM (MAP LENGTH (TAKE k (blists ts w h cs)))`;
val lgk_def = Define `lgk ts w h cs k = MAX_LIST (MAP LENGTH (TAKE k (blists ts w h cs)))`;
val binv_def = Define `binv o' N (ls : num list list) room M0 M k <=>
  (!j. j < k ==> M (cell o' (j + 4)) = Word (n2w (5 + N + SUM (MAP LENGTH (TAKE j ls))))) /\
  (!q. q < SUM (MAP LENGTH (TAKE k ls)) ==> M (cell o' (5 + N + q)) = Word (n2w (EL q (FLAT ls)))) /\
  (!x. (!q. 4 <= q /\ q < room ==> x <> cell o' q) ==> M x = M0 x)`;
val wrs_out = prove(``!xs c M x. (!k. c <= k /\ k < c + LENGTH xs ==> x <> cell o' k) ==> wrs o' c xs M x = M x``,
  Induct >> simp[wrs_def] >> rpt strip_tac >>
  `wrs o' (c + 1) xs ((cell o' c =+ Word (n2w h)) M) x = ((cell o' c =+ Word (n2w h)) M) x` by
     (first_x_assum irule >> rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
  simp[combinTheory.APPLY_UPDATE_THM] >> first_x_assum (qspec_then `c` mp_tac) >> simp[]);
val wrs_in = prove(``!xs c M j. j < LENGTH xs /\ c + LENGTH xs < 2 ** 61 ==> wrs o' c xs M (cell o' (c + j)) = Word (n2w (EL j xs))``,
  Induct >> simp[wrs_def] >> rpt strip_tac >> Cases_on `j`
  >- (simp[] >> `wrs o' (c + 1) xs ((cell o' c =+ Word (n2w h)) M) (cell o' c) = ((cell o' c =+ Word (n2w h)) M) (cell o' c)` by
        (irule wrs_out >> rpt strip_tac >> `c < 2 ** 61 /\ k < 2 ** 61` by fs[] >> `c <> k` by decide_tac >> metis_tac[cell_inj]) >> simp[combinTheory.APPLY_UPDATE_THM]) >>
  first_x_assum (qspecl_then [`c + 1`, `(cell o' c =+ Word (n2w h)) M`, `n`] mp_tac) >> simp[ADD1]);
val cell_inj' = prove(``i < 2305843009213693952 /\ j < 2305843009213693952 ==> (cell b i = cell b j <=> i = j)``, strip_tac >> irule cell_inj >> simp[]);
val filter_cong = prove(``!l. (!x. MEM x l ==> (P x <=> Q x)) ==> FILTER P l = FILTER Q l``, Induct >> rw[] >> fs[]);
val sel_tlist = prove(``0 < ts /\ tx < tw ==> sel (tx * ts) (tx * ts + ts) (ty * ts) (ty * ts + ts) 5 cs = tlist ts tw (ty * tw + tx) cs``,
  strip_tac >> `(ty * tw + tx) MOD tw = tx /\ (ty * tw + tx) DIV tw = ty` by metis_tac[DIV_MULT, MOD_MULT] >>
  simp[sel_def, tlist_def] >> AP_TERM_TAC >> irule filter_cong >> simp[pairTheory.FORALL_PROD] >> rw[touches_ptouch]);
val el_blists = prove(``k < ntiles ts w * ntiles ts h ==> EL k (blists ts w h cs) = tlist ts (ntiles ts w) k cs``,
  simp[blists_def, EL_GENLIST]);
val len_blists = prove(``LENGTH (blists ts w h cs) = ntiles ts w * ntiles ts h``, simp[blists_def]);
val binv_step = prove(``binv o' N ls room M0 M k /\ k < LENGTH ls /\ LENGTH ls = N /\
   5 + N + SUM (MAP LENGTH (TAKE (k + 1) ls)) <= room /\ room < 288230376151711744 ==>
   binv o' N ls room M0 (wrs o' (5 + N + SUM (MAP LENGTH (TAKE k ls))) (EL k ls)
                           ((cell o' (k + 4) =+ Word (n2w (5 + N + SUM (MAP LENGTH (TAKE k ls))))) M)) (k + 1)``,
  strip_tac >> `SUM (MAP LENGTH (TAKE (k + 1) ls)) = SUM (MAP LENGTH (TAKE k ls)) + LENGTH (EL k ls)` by fs[sum_take_suc] >>
  qabbrev_tac `c = SUM (MAP LENGTH (TAKE k ls))` >> qabbrev_tac `M1 = (cell o' (k + 4) =+ Word (n2w (5 + N + c))) M` >>
  `!q. q < 2305843009213693952 /\ (q < 5 + N + c \/ 5 + N + c + LENGTH (EL k ls) <= q) ==> wrs o' (5 + N + c) (EL k ls) M1 (cell o' q) = M1 (cell o' q)` by
     (rpt strip_tac >> irule wrs_out >> qx_gen_tac `kk` >> rpt strip_tac >> `q <> kk /\ kk < 2305843009213693952` by decide_tac >> rfs[cell_inj']) >>
  `!q. q < 2305843009213693952 /\ q <> k + 4 ==> M1 (cell o' q) = M (cell o' q)` by
     (rpt strip_tac >> simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM] >> `k + 4 < 2305843009213693952` by decide_tac >> fs[cell_inj']) >>
  fs[binv_def] >> rpt conj_tac
  >- (rpt strip_tac >> `j + 4 < 5 + N + c /\ j + 4 < 2305843009213693952` by decide_tac >>
      qpat_x_assum `!q. q < 2305843009213693952 /\ (_ \/ _) ==> _` (qspec_then `j + 4` mp_tac) >> impl_tac >- decide_tac >> disch_then SUBST1_TAC >>
      Cases_on `j = k` >- simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM] >>
      `j < k` by decide_tac >> qpat_x_assum `!q. q < 2305843009213693952 /\ q <> _ ==> _` (qspec_then `j + 4` mp_tac) >> simp[])
  >- (rpt strip_tac >> Cases_on `q < c`
      >- (`N + (q + 5) < N + (c + 5) /\ N + (q + 5) < 2305843009213693952 /\ N + (q + 5) <> k + 4` by decide_tac >>
          qpat_x_assum `!q. q < 2305843009213693952 /\ (_ \/ _) ==> _` (qspec_then `N + (q + 5)` mp_tac) >> impl_tac >- decide_tac >> disch_then SUBST1_TAC >>
          qpat_x_assum `!q. q < 2305843009213693952 /\ q <> _ ==> _` (qspec_then `N + (q + 5)` mp_tac) >> fs[])
      >> `?j. q = c + j /\ j < LENGTH (EL k ls)` by (qexists_tac `q - c` >> decide_tac) >> qpat_x_assum `q = c + j` SUBST_ALL_TAC >>
         `N + (c + j + 5) = N + (c + 5) + j` by decide_tac >> pop_assum SUBST1_TAC >> `N + (c + 5) + LENGTH (EL k ls) < 2 ** 61` by (fs[] >> decide_tac) >>
         mp_tac (Q.SPECL [`EL k ls`, `N + (c + 5)`, `M1`, `j`] wrs_in) >> impl_tac >- fs[] >> disch_then SUBST1_TAC >>
         `k < LENGTH ls` by fs[] >> mp_tac (Q.SPECL [`ls`, `k`, `j`] (INST_TYPE [alpha |-> ``:num``] el_flat)) >> impl_tac >- fs[] >> simp[Abbr `c`])
  >> rpt strip_tac >>
     `wrs o' (5 + N + c) (EL k ls) M1 x = M1 x` by (irule wrs_out >> qx_gen_tac `kk` >> rpt strip_tac >> first_x_assum (qspec_then `kk` mp_tac) >> simp[]) >>
     `x <> cell o' (k + 4)` by (qpat_assum `!q. 4 <= q /\ _ ==> _` (qspec_then `k + 4` mp_tac) >> fs[]) >>
     fs[Abbr `M1`, combinTheory.APPLY_UPDATE_THM] >> qpat_x_assum `!x. _ ==> M x = M0 x` irule >> fs[]);
val offs_len = prove(``!cs pc. LENGTH (offs pc cs) = LENGTH cs``, Induct >> simp[offs_def]);
val sum_take_mono = prove(``!ls a b. a <= b ==> SUM (MAP LENGTH (TAKE a ls)) <= SUM (MAP LENGTH (TAKE b ls))``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `a` >> Cases_on `b` >> simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`n`, `n'`] mp_tac) >> simp[]);
val ntiles_lt = prove(``0 < ts ==> (tx * ts < w <=> tx < ntiles ts w)``,
  strip_tac >> simp[ntiles_def, X_LT_DIV, RIGHT_ADD_DISTRIB] >> decide_tac);
val len_tlist = prove(``LENGTH (tlist ts tw t cs) <= LENGTH cs``,
  simp[tlist_def] >> metis_tac[rich_listTheory.LENGTH_FILTER_LEQ, LENGTH_ZIP, offs_len, LENGTH_MAP]);
val max_list_le = prove(``!l n. (!x. MEM x l ==> x <= n) ==> MAX_LIST l <= n``,
  Induct >> simp[MAX_LIST_def] >> rw[MAX_DEF]);
val lgk_le = prove(``lgk ts w h cs k <= LENGTH cs``,
  simp[lgk_def] >> irule max_list_le >> simp[MEM_MAP, blists_def] >> rw[] >>
  imp_res_tac rich_listTheory.MEM_TAKE >> fs[MEM_GENLIST, len_tlist]);
val curk_suc = prove(``k < ntiles ts w * ntiles ts h ==> curk ts w h cs (k + 1) = curk ts w h cs k + LENGTH (EL k (blists ts w h cs))``,
  strip_tac >> simp[curk_def] >> `k < LENGTH (blists ts w h cs)` by simp[len_blists] >> simp[sum_take_suc]);
val lgk_suc = prove(``k < ntiles ts w * ntiles ts h ==> lgk ts w h cs (k + 1) = MAX (lgk ts w h cs k) (LENGTH (EL k (blists ts w h cs)))``,
  strip_tac >> simp[lgk_def] >> irule max_take_suc >> simp[len_blists]);
val curk_mono = prove(``a <= b ==> curk ts w h cs a <= curk ts w h cs b``, simp[curk_def, sum_take_mono]);
val ntiles_le = prove(``0 < ts ==> ntiles ts n <= n``,
  rw[ntiles_def, DIV_LE_X] >> Cases_on `ts` >> fs[MULT_CLAUSES] >> decide_tac);
val ntiles_mul = prove(``0 < ts ==> ntiles ts w * ts <= w + ts - 1``,
  strip_tac >> `ntiles ts w <= (w + ts - 1) DIV ts` by simp[ntiles_def] >> rfs[X_LE_DIV]);
val wcells_dec = prove(``wcells t b wl ==> wcells (dec_clock t) b wl``, simp[wcells_def, panSemTheory.dec_clock_def]);
val wcells_binv = prove(``wcells t b wl /\ binv o' N ls room M0 t.memory k /\ binv o' N ls room M0 M k' /\
    (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) ==> wcells (t with <|locals := l; clock := c; memory := M|>) b wl``,
  rw[wcells_def] >> res_tac >> fs[] >>
  `!q'. 4 <= q' /\ q' < room ==> b + n2w (8 * q) <> cell o' q'` by (rpt strip_tac >> `cell o' q' <> cell b q` by fs[] >> fs[cell_def]) >>
  fs[binv_def] >> res_tac >> fs[]);
val col_goal = ``!r t tx.
  core_in t.code /\ bins_in t.code /\ wcells t b wl /\ cmds_at wl 5 cs /\ LENGTH cs = cnt /\ cnt < 4294967296 /\
  LENGTH wl < 4294967296 /\ room < 2 ** 58 /\ 0 < ts /\ ts <= 2048 /\ w <= 2048 /\ h <= 2048 /\
  tw = ntiles ts w /\ th = ntiles ts h /\ ty < th /\ tx + r = tw /\
  curk ts w h cs (ty * tw + tx) <= room /\
  binv o' (tw * th) (blists ts w h cs) room M0 t.memory (ty * tw + tx) /\
  (!q. q < room ==> cell o' q IN t.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «count» = SOME (ValWord (n2w cnt)) /\
  FLOOKUP t.locals «cur» = SOME (ValWord (n2w (curk ts w h cs (ty * tw + tx)))) /\ FLOOKUP t.locals «room» = SOME (ValWord (n2w room)) /\
  FLOOKUP t.locals «o» = SOME (ValWord o') /\ FLOOKUP t.locals «lx» = SOME (ValWord (n2w (tx * ts))) /\
  FLOOKUP t.locals «ly» = SOME (ValWord (n2w (ty * ts))) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  FLOOKUP t.locals «w» = SOME (ValWord (n2w w)) /\
  FLOOKUP t.locals «t» = SOME (ValWord (n2w (ty * tw + tx))) /\ FLOOKUP t.locals «longest» = SOME (ValWord (n2w (lgk ts w h cs (ty * tw + tx)))) /\
  FLOOKUP t.locals «start» = NONE /\ FLOOKUP t.locals «pc» = NONE /\ FLOOKUP t.locals «i» = NONE /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «hit» = NONE /\
  (8 * cnt + 5) * r < t.clock ==>
  ?ck lc M'.
    if curk ts w h cs (ty * tw + tw) <= room then
      t.clock - (8 * cnt + 5) * r <= ck /\
      evaluate (^col_tm, t) = (NONE, t with <|locals := lc; clock := ck; memory := M'|>) /\
      binv o' (tw * th) (blists ts w h cs) room M0 M' (ty * tw + tw) /\
      FLOOKUP lc «cur» = SOME (ValWord (n2w (curk ts w h cs (ty * tw + tw)))) /\
      FLOOKUP lc «t» = SOME (ValWord (n2w (ty * tw + tw))) /\
      FLOOKUP lc «longest» = SOME (ValWord (n2w (lgk ts w h cs (ty * tw + tw)))) /\
      !x. x <> «cur» /\ x <> «t» /\ x <> «lx» /\ x <> «longest» ==> FLOOKUP lc x = FLOOKUP t.locals x
    else evaluate (^col_tm, t) = (SOME (Return (ValWord 9w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
      !x. (!q. q < room ==> x <> cell o' q) ==> M' x = t.memory x``;
val hold_def = Define `hold (x : bool) = x`;
val col_loop = prove(``^col_goal``,
  (Induct) >>> HEADGOAL
  (rpt strip_tac >> `tx = tw` by decide_tac >> rveq >>
  `ntiles ts w * ts <= w + ts - 1` by (irule ntiles_mul >> fs[]) >>
  `ntiles ts w * ts < 18446744073709551616 /\ w < 18446744073709551616` by decide_tac >>
  `~(ntiles ts w * ts < w)` by fs[ntiles_lt]) >>> HEADGOAL
  (qexistsl_tac [`t.clock`, `t.locals`, `t.memory`] >> fs[] >> once_rewrite_tac [while_th] >>
  fs [panSemTheory.eval_def, asmTheory.word_cmp_def, lo64, flag] >> simp[panSemTheory.state_component_equality]) >>> HEADGOAL
  (rpt strip_tac >> `tx < tw` by decide_tac >> `ntiles ts w = tw /\ ntiles ts h = th` by fs[] >> qpat_x_assum `tw = ntiles ts w` kall_tac >> qpat_x_assum `th = ntiles ts h` kall_tac) >>> HEADGOAL
  (`tw * ts <= w + ts - 1 /\ th * ts <= h + ts - 1` by (rpt (qpat_x_assum `ntiles _ _ = _` (SUBST1_TAC o SYM)) >> rpt conj_tac >> irule ntiles_mul >> fs[])) >>> HEADGOAL
  (`tx * ts < w /\ ty * ts < h` by fs[ntiles_lt]) >>> HEADGOAL
  (`tw <= w /\ th <= h` by (rpt (qpat_x_assum `ntiles _ _ = _` (SUBST1_TAC o SYM)) >> fs[ntiles_le])) >>> HEADGOAL
  (`tw * th <= 2048 * 2048` by (irule LESS_MONO_MULT2 >> decide_tac)) >>> HEADGOAL
  (`(ty + 1) * tw <= th * tw` by (irule LESS_MONO_MULT >> decide_tac)) >>> HEADGOAL
  (`ty * tw + tx < (ty + 1) * tw` by fs[RIGHT_ADD_DISTRIB] >> `ty * tw + tx < th * tw` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `(ty + 1) * tw` >> fs[]) >> `th * tw = tw * th` by simp[MULT_COMM] >> `ty * tw + tx < tw * th` by fs[]) >>> HEADGOAL
  (qabbrev_tac `k = ty * tw + tx`) >>> HEADGOAL
  (`curk ts w h cs k = 5 + tw * th + SUM (MAP LENGTH (TAKE k (blists ts w h cs)))` by fs[curk_def]) >>> HEADGOAL
  (`lgk ts w h cs k <= LENGTH cs` by simp[lgk_le] >> `lgk ts w h cs k <= cnt` by fs[]) >>> HEADGOAL
  (`EL k (blists ts w h cs) = tlist ts tw k cs` by fs[el_blists]) >>> HEADGOAL
  (`sel (tx * ts) (tx * ts + ts) (ty * ts) (ty * ts + ts) 5 cs = EL k (blists ts w h cs)` by (pop_assum SUBST1_TAC >> qunabbrev_tac `k` >> irule sel_tlist >> fs[])) >>> HEADGOAL
  (`tx * ts < 18446744073709551616 /\ w < 18446744073709551616` by decide_tac) >>> HEADGOAL
  (`t.clock <> 0 /\ 8 * cnt + 4 < t.clock - 1` by fs[MULT_CLAUSES] >> qpat_x_assum `!t tx. _ ==> ?ck lc M'. _` (assume_tac o ONCE_REWRITE_RULE [GSYM hold_def]) >> CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV while_th))) >>> HEADGOAL
  (`eval t (Cmp Lower (Var Local «lx») (Var Local «w»)) = SOME (ValWord 1w)` by (simp[panSemTheory.eval_def, asmTheory.word_cmp_def] >> fs[lo64, flag])) >>> HEADGOAL
  (pop_assum (fn th => rewrite_tac [th]) >> qpat_assum `t.clock <> 0` (fn th => rewrite_tac [th]) >> simp[]) >>> HEADGOAL
  (mp_tac (Q.INST [`t` |-> `dec_clock t`, `cur` |-> `curk ts w h cs k`, `tt` |-> `k`, `lg` |-> `lgk ts w h cs k`, `lx` |-> `tx * ts`, `ly` |-> `ty * ts`] col_iter) >> impl_tac >- (imp_res_tac wcells_dec >> fs[] >> fs[panSemTheory.dec_clock_def] >> decide_tac)) >>> HEADGOAL
  (`curk ts w h cs (k + 1) = curk ts w h cs k + LENGTH (EL k (blists ts w h cs))` by (irule curk_suc >> fs[]) >>
  `lgk ts w h cs (k + 1) = MAX (lgk ts w h cs k) (LENGTH (EL k (blists ts w h cs)))` by (irule lgk_suc >> fs[]) >>
  `k + 1 <= ty * tw + tw` by (qunabbrev_tac `k` >> decide_tac) >>
  qpat_x_assum `sel _ _ _ _ _ _ = _` (fn th => rewrite_tac [th]) >>
  Cases_on `curk ts w h cs k + LENGTH (EL k (blists ts w h cs)) <= room` >> asm_rewrite_tac[] >> strip_tac) >>> HEADGOAL
  (`curk ts w h cs (k + 1) <= room` by (qpat_assum `curk _ _ _ _ (k + 1) = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC)) >>> HEADGOAL
  (qabbrev_tac `T1 = t with <|locals := lc; clock := ck; memory := M'|>`) >>> HEADGOAL
  (`dec_clock t with <|locals := lc; clock := ck; memory := M'|> = T1` by simp[Abbr `T1`, panSemTheory.dec_clock_def, panSemTheory.state_component_equality]) >>> HEADGOAL
  (qpat_x_assum `evaluate _ = (NONE, _)` mp_tac >> pop_assum (fn th => rewrite_tac [th]) >> strip_tac) >>> HEADGOAL
  (pop_assum (fn th => rewrite_tac [th]) >> simp[]) >>> HEADGOAL
  (`LENGTH (blists ts w h cs) = tw * th` by fs[len_blists]) >>> HEADGOAL
  (sg `binv o' (tw * th) (blists ts w h cs) room M0 M' (k + 1)`) >>> HEADGOAL
  (qpat_assum `M' = _` SUBST1_TAC >> `(dec_clock t).memory = t.memory` by simp[panSemTheory.dec_clock_def] >> pop_assum SUBST1_TAC) >>> HEADGOAL
  (qpat_assum `curk _ _ _ _ k = _` (fn th => rewrite_tac [th])) >>> HEADGOAL
  (qpat_assum `EL k _ = tlist _ _ _ _` (fn th => rewrite_tac [GSYM th]) >> irule binv_step) >>> HEADGOAL
  (`SUM (MAP LENGTH (TAKE (k + 1) (blists ts w h cs))) = SUM (MAP LENGTH (TAKE k (blists ts w h cs))) + LENGTH (EL k (blists ts w h cs))` by (irule sum_take_suc >> fs[]) >> `5 + tw * th + SUM (MAP LENGTH (TAKE (k + 1) (blists ts w h cs))) <= room` by (pop_assum SUBST1_TAC >> qpat_x_assum `curk _ _ _ _ k + _ <= room` mp_tac >> qpat_assum `curk _ _ _ _ k = _` SUBST1_TAC >> decide_tac)) >>> HEADGOAL
  (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>> HEADGOAL
  (`!y. (!q. q < room ==> y <> cell o' q) ==> M' y = t.memory y` by (rpt strip_tac >>
  qpat_assum `binv _ _ _ _ _ M' _` (mp_tac o REWRITE_RULE [binv_def]) >> qpat_assum `binv _ _ _ _ _ t.memory _` (mp_tac o REWRITE_RULE [binv_def]) >>
  rpt strip_tac >> qpat_x_assum `!x. _ ==> M' x = M0 x` (qspec_then `y` mp_tac) >> qpat_x_assum `!x. _ ==> t.memory x = M0 x` (qspec_then `y` mp_tac) >> fs[])) >>> HEADGOAL
  (mp_tac (Q.INST [`N` |-> `tw * th`, `ls` |-> `blists ts w h cs`, `k'` |-> `k + 1`, `M` |-> `M'`, `l` |-> `lc`, `c` |-> `ck`] wcells_binv) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac) >>> HEADGOAL
  (`ty * tw + (tx + 1) = k + 1` by simp[Abbr `k`]) >>> HEADGOAL
  (`(tx + 1) * ts = tx * ts + ts` by simp[RIGHT_ADD_DISTRIB]) >>> HEADGOAL
  (`r + (tx + 1) = tw` by decide_tac) >>> HEADGOAL
  (qpat_x_assum `hold _` (mp_tac o Q.SPECL [`T1`, `tx + 1`] o REWRITE_RULE [hold_def]) >> impl_tac) >>> HEADGOAL
  (simp_tac (srw_ss()) [Abbr `T1`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (qpat_assum `ty * tw + (tx + 1) = k + 1` (fn th => rewrite_tac [th])) >> TRY (first_assum ACCEPT_TAC) >> TRY (qpat_assum `(tx + 1) * ts = _` (fn th => rewrite_tac [th])) >> fs[panSemTheory.dec_clock_def, MULT_CLAUSES]) >>> HEADGOAL
  (Cases_on `curk ts w h cs (tw + tw * ty) <= room`) >>> HEADGOAL
  (first_assum (fn th => rewrite_tac [th])) >>> HEADGOAL
  (strip_tac) >>> HEADGOAL
  (qexistsl_tac [`ck'`, `lc'`, `M''`]) >>> HEADGOAL
  (qpat_x_assum `if _ then _ else _` mp_tac >> qpat_assum `curk _ _ _ _ (tw + tw * ty) <= room` (fn th => simp[th, Abbr `T1`]) >> strip_tac) >>> HEADGOAL
  (simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[panSemTheory.dec_clock_def, MULT_CLAUSES, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> decide_tac) >>> HEADGOAL
  (first_assum (fn th => rewrite_tac [th])) >>> HEADGOAL
  (strip_tac) >>> HEADGOAL
  (qpat_x_assum `if _ then _ else _` mp_tac) >>> HEADGOAL
  (qpat_assum `~(curk _ _ _ _ (tw + tw * ty) <= room)` (fn th => simp[th, Abbr `T1`])) >>> HEADGOAL
  (strip_tac >> simp[] >> qexistsl_tac [`ck'`, `M''`] >> simp[] >> rpt strip_tac >> fs[] >> qpat_x_assum `!y. _ ==> M' y = t.memory y` (qspec_then `x` mp_tac) >> qpat_assum `M' = _` SUBST1_TAC >> simp[panSemTheory.dec_clock_def] >> fs[panSemTheory.dec_clock_def]) >>> HEADGOAL
  (`curk ts w h cs (k + 1) <= curk ts w h cs (tw + tw * ty)` by (irule curk_mono >> fs[Abbr `k`])) >>> HEADGOAL
  (`~(curk ts w h cs (tw + tw * ty) <= room)` by decide_tac) >>> HEADGOAL
  (qexistsl_tac [`ck`, `FEMPTY`, `M'`] >> qpat_assum `~(curk _ _ _ _ (tw + tw * ty) <= room)` (fn th => rewrite_tac [th]) >> qpat_assum `evaluate _ = (SOME _, _)` (fn th => rewrite_tac [th]) >> simp[panSemTheory.dec_clock_def, panSemTheory.state_component_equality] >> fs[panSemTheory.dec_clock_def]));
val wcells_locals = prove(``wcells (t with locals := l) b wl <=> wcells t b wl``, simp[wcells_def]);
val row_body = rand row_tm;
val row_goal = ``core_in t.code /\ bins_in t.code /\ wcells t b wl /\ cmds_at wl 5 cs /\ LENGTH cs = cnt /\ cnt < 4294967296 /\
  LENGTH wl < 4294967296 /\ room < 2 ** 58 /\ 0 < ts /\ ts <= 2048 /\ w <= 2048 /\ h <= 2048 /\
  ntiles ts w = tw /\ ntiles ts h = th /\ ty < th /\
  curk ts w h cs (ty * tw) <= room /\
  binv o' (tw * th) (blists ts w h cs) room M0 t.memory (ty * tw) /\
  (!q. q < room ==> cell o' q IN t.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «count» = SOME (ValWord (n2w cnt)) /\
  FLOOKUP t.locals «cur» = SOME (ValWord (n2w (curk ts w h cs (ty * tw)))) /\ FLOOKUP t.locals «room» = SOME (ValWord (n2w room)) /\
  FLOOKUP t.locals «o» = SOME (ValWord o') /\ FLOOKUP t.locals «lx» = NONE /\
  FLOOKUP t.locals «ly» = SOME (ValWord (n2w (ty * ts))) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  FLOOKUP t.locals «w» = SOME (ValWord (n2w w)) /\
  FLOOKUP t.locals «t» = SOME (ValWord (n2w (ty * tw))) /\ FLOOKUP t.locals «longest» = SOME (ValWord (n2w (lgk ts w h cs (ty * tw)))) /\
  FLOOKUP t.locals «start» = NONE /\ FLOOKUP t.locals «pc» = NONE /\ FLOOKUP t.locals «i» = NONE /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «hit» = NONE /\
  (8 * cnt + 5) * tw < t.clock ==>
  ?ck lc M'.
    if curk ts w h cs (ty * tw + tw) <= room then
      t.clock - (8 * cnt + 5) * tw <= ck /\
      evaluate (^row_body, t) = (NONE, t with <|locals := lc; clock := ck; memory := M'|>) /\
      binv o' (tw * th) (blists ts w h cs) room M0 M' (ty * tw + tw) /\
      FLOOKUP lc «cur» = SOME (ValWord (n2w (curk ts w h cs (ty * tw + tw)))) /\
      FLOOKUP lc «t» = SOME (ValWord (n2w (ty * tw + tw))) /\
      FLOOKUP lc «ly» = SOME (ValWord (n2w (ty * ts + ts))) /\
      FLOOKUP lc «longest» = SOME (ValWord (n2w (lgk ts w h cs (ty * tw + tw)))) /\
      !x. x <> «cur» /\ x <> «t» /\ x <> «ly» /\ x <> «longest» ==> FLOOKUP lc x = FLOOKUP t.locals x
    else evaluate (^row_body, t) = (SOME (Return (ValWord 9w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
      !x. (!q. q < room ==> x <> cell o' q) ==> M' x = t.memory x``;
val row_iter = prove(``^row_goal``,
  (strip_tac >> simp[Once panSemTheory.evaluate_def] >> simp (pss2 @ [FLOOKUP_UPDATE]) >> qmatch_goalsub_abbrev_tac `evaluate (While _ _, T2)`) >>> HEADGOAL
  (mp_tac (Q.SPECL [`tw`, `T2`, `0`] col_loop) >> impl_tac) >>> HEADGOAL
  (simp[Abbr `T2`, FLOOKUP_UPDATE, wcells_locals] >> fs[]) >>> HEADGOAL
  (strip_tac >> Cases_on `curk ts w h cs (ty * tw + tw) <= room` >> fs[]) >>> HEADGOAL
  (qpat_assum `!x. _ ==> FLOOKUP lc x = _` (fn th => assume_tac (Q.SPEC `«ly»` th) >> assume_tac (Q.SPEC `«ts»` th)) >> fs[Abbr `T2`, FLOOKUP_UPDATE] >>
  qexistsl_tac [`ck`, `(lc |+ («ly», ValWord (n2w (ty * ts + ts)))) \\ «lx»`, `M'`] >>
  simp (pss2 @ [FLOOKUP_UPDATE, wordsTheory.word_add_n2w, panSemTheory.state_component_equality, DOMSUB_FLOOKUP_THM, panSemTheory.shape_of_def])) >>> HEADGOAL
  (rw[] >> fs[]) >>> HEADGOAL
  (qexistsl_tac [`ck`, `M'`] >> simp[Abbr `T2`, panSemTheory.state_component_equality] >> fs[Abbr `T2`]));
val row_lgoal = ``!r t ty.
  core_in t.code /\ bins_in t.code /\ wcells t b wl /\ cmds_at wl 5 cs /\ LENGTH cs = cnt /\ cnt < 4294967296 /\
  LENGTH wl < 4294967296 /\ room < 2 ** 58 /\ 0 < ts /\ ts <= 2048 /\ w <= 2048 /\ h <= 2048 /\
  ntiles ts w = tw /\ ntiles ts h = th /\ ty + r = th /\
  curk ts w h cs (ty * tw) <= room /\
  binv o' (tw * th) (blists ts w h cs) room M0 t.memory (ty * tw) /\
  (!q. q < room ==> cell o' q IN t.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «count» = SOME (ValWord (n2w cnt)) /\
  FLOOKUP t.locals «cur» = SOME (ValWord (n2w (curk ts w h cs (ty * tw)))) /\ FLOOKUP t.locals «room» = SOME (ValWord (n2w room)) /\
  FLOOKUP t.locals «o» = SOME (ValWord o') /\ FLOOKUP t.locals «lx» = NONE /\
  FLOOKUP t.locals «ly» = SOME (ValWord (n2w (ty * ts))) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  FLOOKUP t.locals «w» = SOME (ValWord (n2w w)) /\ FLOOKUP t.locals «h» = SOME (ValWord (n2w h)) /\
  FLOOKUP t.locals «t» = SOME (ValWord (n2w (ty * tw))) /\ FLOOKUP t.locals «longest» = SOME (ValWord (n2w (lgk ts w h cs (ty * tw)))) /\
  FLOOKUP t.locals «start» = NONE /\ FLOOKUP t.locals «pc» = NONE /\ FLOOKUP t.locals «i» = NONE /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «hit» = NONE /\
  ((8 * cnt + 5) * tw + 1) * r < t.clock ==>
  ?ck lc M'.
    if curk ts w h cs (th * tw) <= room then
      t.clock - ((8 * cnt + 5) * tw + 1) * r <= ck /\
      evaluate (^row_tm, t) = (NONE, t with <|locals := lc; clock := ck; memory := M'|>) /\
      binv o' (tw * th) (blists ts w h cs) room M0 M' (th * tw) /\
      FLOOKUP lc «cur» = SOME (ValWord (n2w (curk ts w h cs (th * tw)))) /\
      FLOOKUP lc «t» = SOME (ValWord (n2w (th * tw))) /\
      FLOOKUP lc «longest» = SOME (ValWord (n2w (lgk ts w h cs (th * tw)))) /\
      !x. x <> «cur» /\ x <> «t» /\ x <> «ly» /\ x <> «longest» ==> FLOOKUP lc x = FLOOKUP t.locals x
    else evaluate (^row_tm, t) = (SOME (Return (ValWord 9w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
      !x. (!q. q < room ==> x <> cell o' q) ==> M' x = t.memory x``;
val row_loop = prove(``^row_lgoal``,
  (Induct) >>> HEADGOAL
  (rpt strip_tac >> `ty = th` by decide_tac >> qpat_x_assum `ty = th` SUBST_ALL_TAC >>
  `~(th * ts < h)` by (qpat_x_assum `ntiles ts h = th` (SUBST_ALL_TAC o SYM) >> fs[ntiles_lt]) >>
  `th * ts <= h + ts - 1` by (qpat_x_assum `ntiles ts h = th` (SUBST_ALL_TAC o SYM) >> irule ntiles_mul >> fs[]) >>
  `th * ts < 18446744073709551616 /\ h < 18446744073709551616` by decide_tac >>
  qexistsl_tac [`t.clock`, `t.locals`, `t.memory`] >> CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV while_th)) >>
  `eval t (Cmp Lower (Var Local «ly») (Var Local «h»)) = SOME (ValWord 0w)` by (simp[panSemTheory.eval_def, asmTheory.word_cmp_def] >> fs[lo64, flag]) >>
  pop_assum (fn th => rewrite_tac [th]) >> simp[panSemTheory.state_component_equality] >> fs[]) >>> HEADGOAL
  (rpt strip_tac >> `ty < th` by decide_tac) >>> HEADGOAL
  (`ty * ts < h` by (qpat_assum `ntiles ts h = th` (SUBST_ALL_TAC o SYM) >> fs[ntiles_lt])) >>> HEADGOAL
  (`ty * ts < 18446744073709551616 /\ h < 18446744073709551616` by decide_tac) >>> HEADGOAL
  (`t.clock <> 0 /\ (8 * cnt + 5) * tw < t.clock - 1` by fs[MULT_CLAUSES]) >>> HEADGOAL
  (qpat_x_assum `!t ty. _ ==> ?ck lc M'. _` (assume_tac o ONCE_REWRITE_RULE [GSYM hold_def])) >>> HEADGOAL
  (CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV while_th))) >>> HEADGOAL
  (`eval t (Cmp Lower (Var Local «ly») (Var Local «h»)) = SOME (ValWord 1w)` by (simp[panSemTheory.eval_def, asmTheory.word_cmp_def] >> fs[lo64, flag])) >>> HEADGOAL
  (pop_assum (fn th => rewrite_tac [th]) >> qpat_assum `t.clock <> 0` (fn th => rewrite_tac [th]) >> simp[]) >>> HEADGOAL
  (mp_tac (Q.INST [`t` |-> `dec_clock t`] row_iter) >> impl_tac) >>> HEADGOAL
  (imp_res_tac wcells_dec >> fs[] >> fs[panSemTheory.dec_clock_def]) >>> HEADGOAL
  (`(ty + 1) * tw <= th * tw` by (irule LESS_MONO_MULT >> decide_tac)) >>> HEADGOAL
  (`ty * tw + tw <= th * tw` by (qpat_x_assum `(ty + 1) * tw <= _` mp_tac >> rewrite_tac [RIGHT_ADD_DISTRIB, MULT_LEFT_1])) >>> HEADGOAL
  (`curk ts w h cs (ty * tw + tw) <= curk ts w h cs (th * tw)` by (irule curk_mono >> fs[])) >>> HEADGOAL
  (Cases_on `curk ts w h cs (ty * tw + tw) <= room` >> asm_rewrite_tac[] >> strip_tac) >>> HEADGOAL
  (qabbrev_tac `T1 = t with <|locals := lc; clock := ck; memory := M'|>`) >>> HEADGOAL
  (`dec_clock t with <|locals := lc; clock := ck; memory := M'|> = T1` by simp[Abbr `T1`, panSemTheory.dec_clock_def, panSemTheory.state_component_equality]) >>> HEADGOAL
  (qpat_x_assum `evaluate _ = (NONE, _)` mp_tac >> pop_assum (fn th => rewrite_tac [th]) >> strip_tac) >>> HEADGOAL
  (pop_assum (fn th => rewrite_tac [th]) >> simp[]) >>> HEADGOAL
  (mp_tac (Q.INST [`N` |-> `tw * th`, `ls` |-> `blists ts w h cs`, `k` |-> `ty * tw`, `k'` |-> `ty * tw + tw`, `M` |-> `M'`, `l` |-> `lc`, `c` |-> `ck`] wcells_binv) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac) >>> HEADGOAL
  (`!y. (!q. q < room ==> y <> cell o' q) ==> M' y = t.memory y` by (rpt strip_tac >>
  qpat_assum `binv _ _ _ _ _ M' _` (mp_tac o REWRITE_RULE [binv_def]) >> qpat_assum `binv _ _ _ _ _ t.memory _` (mp_tac o REWRITE_RULE [binv_def]) >>
  rpt strip_tac >> qpat_x_assum `!x. _ ==> M' x = M0 x` (qspec_then `y` mp_tac) >> qpat_x_assum `!x. _ ==> t.memory x = M0 x` (qspec_then `y` mp_tac) >> fs[])) >>> HEADGOAL
  (`(ty + 1) * tw = ty * tw + tw /\ (ty + 1) * ts = ty * ts + ts` by simp[RIGHT_ADD_DISTRIB] >> `r + (ty + 1) = th` by decide_tac) >>> HEADGOAL
  (qpat_x_assum `hold _` (mp_tac o Q.SPECL [`T1`, `ty + 1`] o REWRITE_RULE [hold_def]) >> impl_tac) >>> HEADGOAL
  (simp_tac (srw_ss()) [Abbr `T1`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (qpat_assum `(ty + 1) * tw = _` (fn th => rewrite_tac [th])) >> TRY (qpat_assum `(ty + 1) * ts = _` (fn th => rewrite_tac [th])) >> TRY (first_assum ACCEPT_TAC) >> fs[panSemTheory.dec_clock_def, MULT_CLAUSES]) >>> HEADGOAL
  (Cases_on `curk ts w h cs (th * tw) <= room` >> first_assum (fn th => rewrite_tac [th]) >> strip_tac) >>> HEADGOAL
  (qexistsl_tac [`ck'`, `lc'`, `M''`] >> `T1 with <|locals := lc'; clock := ck'; memory := M''|> = t with <|locals := lc'; memory := M''; clock := ck'|>` by simp[Abbr `T1`, panSemTheory.state_component_equality] >> `T1.clock = ck /\ T1.locals = lc` by simp[Abbr `T1`] >> RULE_ASSUM_TAC (REWRITE_RULE [ASSUME ``T1 with <|locals := lc'; clock := ck'; memory := M''|> = t with <|locals := lc'; memory := M''; clock := ck'|>``, ASSUME ``T1.clock = ck /\ T1.locals = lc``])) >>> HEADGOAL
  (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fs[panSemTheory.dec_clock_def] >> NO_TAC) >> fs[panSemTheory.dec_clock_def, MULT_CLAUSES, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> decide_tac) >>> HEADGOAL
  (qexistsl_tac [`ck'`, `M''`] >> `T1 with <|locals := FEMPTY; clock := ck'; memory := M''|> = t with <|locals := FEMPTY; memory := M''; clock := ck'|>` by simp[Abbr `T1`, panSemTheory.state_component_equality] >> fs[] >> rpt strip_tac >> fs[Abbr `T1`]) >>> HEADGOAL
  (`~(curk ts w h cs (th * tw) <= room)` by decide_tac >> qexistsl_tac [`ck`, `FEMPTY`, `M'`] >> qpat_assum `~(curk _ _ _ _ (th * tw) <= room)` (fn th => rewrite_tac [th]) >> qpat_assum `evaluate _ = (SOME _, _)` (fn th => rewrite_tac [th]) >> simp[panSemTheory.dec_clock_def, panSemTheory.state_component_equality] >> fs[panSemTheory.dec_clock_def]));
val ceil_tm = ``(While (Cmp Lower (Var Local «acc») (Var Local bv))
   (Seq (Seq (Annot «location» l1) (Assign Local «acc» (Op Add [Var Local «acc»; Var Local «ts»])))
        (Seq (Annot «location» l2) (Assign Local cv (Op Add [Var Local cv; Const 1w]))))) : 64 panLang$prog``;
val lo64' = prove(``a < 18446744073709551616 /\ b < 18446744073709551616 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val ceil_loop = prove(``!r (t : (64, 'ffi) panSem$state) j. cv <> «acc» /\ cv <> «ts» /\ bv <> «acc» /\ bv <> cv /\
  FLOOKUP t.locals «acc» = SOME (ValWord (n2w (j * ts))) /\ FLOOKUP t.locals cv = SOME (ValWord (n2w j)) /\
  FLOOKUP t.locals bv = SOME (ValWord (n2w n)) /\ FLOOKUP t.locals «ts» = SOME (ValWord (n2w ts)) /\
  0 < ts /\ ts <= 2048 /\ n <= 2048 /\ j + r = ntiles ts n /\ r < t.clock ==>
  ?lc. evaluate (^ceil_tm, t) = (NONE, t with <|locals := lc; clock := t.clock - r|>) /\
       FLOOKUP lc «acc» = SOME (ValWord (n2w (ntiles ts n * ts))) /\ FLOOKUP lc cv = SOME (ValWord (n2w (ntiles ts n))) /\
       !x. x <> «acc» /\ x <> cv ==> FLOOKUP lc x = FLOOKUP t.locals x``,
  (Induct) >>> HEADGOAL
  (rpt strip_tac >> `j = ntiles ts n` by decide_tac >> qpat_x_assum `j = _` SUBST_ALL_TAC) >>> HEADGOAL
  (`ntiles ts n * ts <= n + ts - 1` by (irule ntiles_mul >> fs[])) >>> HEADGOAL
  (`~(ntiles ts n * ts < n)` by fs[ntiles_lt]) >>> HEADGOAL
  (`ntiles ts n * ts < 18446744073709551616 /\ n < 18446744073709551616` by decide_tac) >>> HEADGOAL
  (qexists_tac `t.locals` >> CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV while_th))) >>> HEADGOAL
  (`eval t (Cmp Lower (Var Local «acc») (Var Local bv)) = SOME (ValWord 0w)` by (simp[panSemTheory.eval_def, asmTheory.word_cmp_def] >> fs[lo64, flag])) >>> HEADGOAL
  (pop_assum (fn th => rewrite_tac [th]) >> simp[panSemTheory.state_component_equality]) >>> HEADGOAL
  (rpt strip_tac >> `j < ntiles ts n` by decide_tac) >>> HEADGOAL
  (`j * ts < n` by fs[ntiles_lt]) >>> HEADGOAL
  (`ntiles ts n * ts <= n + ts - 1` by (irule ntiles_mul >> fs[])) >>> HEADGOAL
  (`(j + 1) * ts <= ntiles ts n * ts` by (irule LESS_MONO_MULT >> decide_tac)) >>> HEADGOAL
  (`j * ts + ts <= ntiles ts n * ts` by (qpat_x_assum `(j + 1) * ts <= _` mp_tac >> rewrite_tac [RIGHT_ADD_DISTRIB, MULT_LEFT_1])) >>> HEADGOAL
  (`ntiles ts n <= n` by fs[ntiles_le]) >>> HEADGOAL
  (`j * ts < 18446744073709551616 /\ j * ts + ts < 18446744073709551616 /\ n < 18446744073709551616 /\ j + 1 < 18446744073709551616` by decide_tac) >>> HEADGOAL
  (CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV while_th))) >>> HEADGOAL
  (`eval t (Cmp Lower (Var Local «acc») (Var Local bv)) = SOME (ValWord 1w)` by (simp[panSemTheory.eval_def, asmTheory.word_cmp_def] >> fs[lo64, flag])) >>> HEADGOAL
  (pop_assum (fn th => rewrite_tac [th]) >> `t.clock <> 0` by decide_tac >> pop_assum (fn th => rewrite_tac [th])) >>> HEADGOAL
  (simp (pss2 @ [FLOOKUP_UPDATE, panSemTheory.dec_clock_def, wordsTheory.word_add_n2w, panSemTheory.shape_of_def])) >>> HEADGOAL
  (qmatch_goalsub_abbrev_tac `evaluate (While _ _, T1)`) >>> HEADGOAL
  (first_x_assum (qspecl_then [`T1`, `j + 1`] mp_tac) >> impl_tac >- (simp[Abbr `T1`, FLOOKUP_UPDATE, RIGHT_ADD_DISTRIB] >> fs[] >> decide_tac)) >>> HEADGOAL
  (strip_tac >> qexists_tac `lc` >> simp[Abbr `T1`, panSemTheory.state_component_equality] >> rw[FLOOKUP_UPDATE] >> fs[FLOOKUP_UPDATE]));
val el4 = prove(``!n a b c d (r : num list). EL (n + 4) (a :: b :: c :: d :: r) = EL n r``,
  rpt gen_tac >> `n + 4 = SUC (SUC (SUC (SUC n)))` by decide_tac >> asm_rewrite_tac [EL, TL]);
(* A command's words by its opcode: one goal an opcode, then one for the unknown ones. *)
val by_opcode = let fun go [] = all_tac
                      | go (k :: ks) = Cases_on [QUOTE ("h = " ^ Int.toString k ^ "w")] >| [asm_simp_tac (srw_ss()) [], asm_simp_tac (srw_ss()) [] >> go ks]
                in go [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] end;
val dcmds_len = prove(``!n ws cs. dcmds n ws = SOME cs ==> LENGTH cs = n``,
  (Induct >- rw[fdSpecTheory.dcmds_def]) >> simp[fdSpecTheory.dcmds_def] >> Cases >> simp[] >> by_opcode >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> res_tac >> simp[]);
val decode_count = prove(``decode wl = SOME (w, h, cs) ==> w2n (EL 2 wl) = LENGTH cs``,
  simp[fdSpecTheory.decode_def] >> BasicProvers.EVERY_CASE_TAC >> rw[] >> imp_res_tac dcmds_len >> simp[]);
val binsn_def = Define `binsn ts w h cs =
  [ts; ntiles ts w; ntiles ts h; MAX_LIST (MAP LENGTH (blists ts w h cs))] ++
  GENLIST (\t. 5 + LENGTH (blists ts w h cs) + SUM (MAP LENGTH (TAKE t (blists ts w h cs)))) (LENGTH (blists ts w h cs) + 1) ++
  FLAT (blists ts w h cs)`;
val bins_binsn = prove(``bins ts w h cs = MAP n2w (binsn ts w h cs)``, simp[bins_def, binsn_def]);
val len_binsn = prove(``LENGTH (binsn ts w h cs) = 5 + ntiles ts w * ntiles ts h + LENGTH (FLAT (blists ts w h cs))``,
  simp[binsn_def, len_blists]);
val sum_len_flat = prove(``!ls. SUM (MAP LENGTH ls) = LENGTH (FLAT ls)``, Induct >> simp[]);
val take_all = prove(``TAKE (ntiles ts w * ntiles ts h) (blists ts w h cs) = blists ts w h cs``, simp[TAKE_LENGTH_ID_rwt, len_blists]);
val curk_all = prove(``curk ts w h cs (ntiles ts w * ntiles ts h) = LENGTH (binsn ts w h cs)``,
  rewrite_tac[curk_def, take_all, sum_len_flat, len_binsn] >> simp[]);
val lgk_all = prove(``lgk ts w h cs (ntiles ts w * ntiles ts h) = MAX_LIST (MAP LENGTH (blists ts w h cs))``,
  rewrite_tac[lgk_def, take_all]);
val el_binsn_hdr = prove(``EL 0 (binsn ts w h cs) = ts /\ EL 1 (binsn ts w h cs) = ntiles ts w /\ EL 2 (binsn ts w h cs) = ntiles ts h /\
  EL 3 (binsn ts w h cs) = MAX_LIST (MAP LENGTH (blists ts w h cs))``, simp[binsn_def]);
val el_binsn_off = prove(``j <= ntiles ts w * ntiles ts h ==>
  EL (j + 4) (binsn ts w h cs) = 5 + ntiles ts w * ntiles ts h + SUM (MAP LENGTH (TAKE j (blists ts w h cs)))``,
  strip_tac >> simp[binsn_def, el4, EL_APPEND1, EL_GENLIST, len_blists]);
val el_binsn_ent = prove(``q < LENGTH (FLAT (blists ts w h cs)) ==>
  EL (5 + ntiles ts w * ntiles ts h + q) (binsn ts w h cs) = EL q (FLAT (blists ts w h cs))``,
  strip_tac >> `5 + ntiles ts w * ntiles ts h + q = (q + (ntiles ts w * ntiles ts h + 1)) + 4` by decide_tac >>
  pop_assum SUBST1_TAC >> simp_tac std_ss [binsn_def, APPEND, el4] >> simp[EL_APPEND2, len_blists]);
val hd_binsn = prove(``HD (binsn ts w h cs) = ts``, simp[binsn_def]);
val binv_zero = prove(``binv o' N ls room M M 0``, simp[binv_def]);
val bres_def = Define `bres ts room w h cs = if ts = 0 \/ 2048 < ts then 11n else if room < LENGTH (binsn ts w h cs) then 9 else 0`;
val bins_body = rhs (concl bins_body_def);
val w2w_lt = prove(``x < 4294967296 ==> (w2w (n2w x : word32) : word64) = n2w x``, rw[wordsTheory.w2w_def]);
val bgoal = ``core_in s.code /\ bins_in s.code /\ s.locals = FEMPTY |+ («k», ValWord k) /\
  k IN s.memaddrs /\ k + 16w IN s.memaddrs /\ k + 24w IN s.memaddrs /\ k + 32w IN s.memaddrs /\ k + 48w IN s.memaddrs /\ k + 56w IN s.memaddrs /\
  s.memory k = Word b /\ s.memory (k + 16w) = Word (n2w ts) /\ s.memory (k + 24w) = Word o' /\ s.memory (k + 32w) = Word (n2w room) /\
  ts < 4294967296 /\ room < 2 ** 58 /\
  wcells s b wl /\ decode wl = SOME (w, h, cs) /\ LENGTH wl < 4294967296 /\
  (!q. q < room ==> cell o' q IN s.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  (!q. q < room ==> cell o' q <> k + 48w /\ cell o' q <> k + 56w) /\
  (0 < ts /\ ts <= 2048 ==> ntiles ts w + ntiles ts h + ((8 * LENGTH cs + 5) * ntiles ts w + 1) * ntiles ts h < s.clock) ==>
  ?s'. evaluate (^bins_body, s) = (SOME (Return (ValWord (n2w (bres ts room w h cs)))), s') /\
     (!x. (!q. q < room ==> x <> cell o' q) /\ x <> k + 48w /\ x <> k + 56w ==> s'.memory x = s.memory x) /\
     (bres ts room w h cs = 0 ==>
        (!q. q < LENGTH (binsn ts w h cs) ==> s'.memory (cell o' q) = Word (n2w (EL q (binsn ts w h cs)))) /\
        s'.memory (k + 48w) = Word (n2w (LENGTH (binsn ts w h cs))) /\
        s'.memory (k + 56w) = Word (n2w (MAX_LIST (MAP LENGTH (blists ts w h cs)))))``;
val ceil_tw = Q.INST [`n` |-> `w`] (INST_TY_TERM (match_term ceil_tm tw_tm) ceil_loop);
val ceil_th = Q.INST [`n` |-> `h`] (INST_TY_TERM (match_term ceil_tm th_tm) ceil_loop);
val bins_correct = prove(``^bgoal``,
  (strip_tac >> imp_res_tac decode_facts >> imp_res_tac decode_count) >>> HEADGOAL
  (`!q. q < LENGTH wl ==> b + n2w (8 * q) IN s.memaddrs /\ s.memory (b + n2w (8 * q)) = Word (w2w (EL q wl))` by fs[wcells_def]) >>> HEADGOAL
  (`b + 16w IN s.memaddrs /\ s.memory (b + 16w) = Word (n2w (LENGTH cs)) /\ b + 24w IN s.memaddrs /\ s.memory (b + 24w) = Word (n2w w) /\
   b + 32w IN s.memaddrs /\ s.memory (b + 32w) = Word (n2w h)` by
   (first_assum (qspec_then `2` mp_tac) >> first_assum (qspec_then `3` mp_tac) >> first_x_assum (qspec_then `4` mp_tac) >> simp[] >>
    `w2w (EL 2 wl) = (n2w (LENGTH cs) : word64)` by (qpat_x_assum `w2n _ = LENGTH cs` (SUBST1_TAC o SYM) >> simp[wordsTheory.w2w_def]) >>
    fs[w2w_lt])) >>> HEADGOAL
  (`(n2w ts = (0w : word64) <=> ts = 0) /\ ((2048w : word64) <+ n2w ts <=> 2048 < ts)` by (rpt conj_tac >> simp[wordsTheory.word_lo_n2w])) >>> HEADGOAL
  (Cases_on `ts = 0 \/ 2048 < ts`) >>> HEADGOAL
  (`bres ts room w h cs = 11` by fs[bres_def] >> pop_assum (fn th => rewrite_tac [th]) >> fs (pss2 @ [FLOOKUP_UPDATE]) >> rw[] >> fs[]) >>> HEADGOAL
  (simp (pss2 @ [FLOOKUP_UPDATE]) >> qmatch_goalsub_abbrev_tac `evaluate (While _ _, T2)`) >>> HEADGOAL
  (qspecl_then [`ntiles ts w`, `T2`, `0`] mp_tac ceil_tw >> impl_tac >- (simp[Abbr `T2`, FLOOKUP_UPDATE] >> decide_tac) >> strip_tac) >>> HEADGOAL
  (qpat_x_assum `evaluate _ = _` (fn th => rewrite_tac [th]) >> simp (pss2 @ [FLOOKUP_UPDATE, Abbr `T2`])) >>> HEADGOAL
  (qmatch_goalsub_abbrev_tac `evaluate (While _ _, T3)` >> qspecl_then [`ntiles ts h`, `T3`, `0`] mp_tac ceil_th >> impl_tac >- (simp[Abbr `T3`, FLOOKUP_UPDATE] >> fs[Abbr `T2`, FLOOKUP_UPDATE] >> decide_tac) >> strip_tac) >>> HEADGOAL
  (qpat_x_assum `evaluate (While _ _, T3) = _` (fn th => rewrite_tac [th]) >> simp (pss2 @ [FLOOKUP_UPDATE, Abbr `T3`])) >>> HEADGOAL
  (`ntiles ts w <= w /\ ntiles ts h <= h` by fs[ntiles_le] >> `ntiles ts w * ntiles ts h <= 2048 * 2048` by (irule LESS_MONO_MULT2 >> fs[])) >>> HEADGOAL
  (`n2w (ntiles ts h) * n2w (ntiles ts w) + (5w : word64) = n2w (ntiles ts w * ntiles ts h + 5)` by simp[wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >>
  pop_assum (fn th => rewrite_tac [th]) >>
  `n2w room <+ (n2w (ntiles ts w * ntiles ts h + 5) : word64) <=> room < ntiles ts w * ntiles ts h + 5` by (irule lo64' >> fs[]) >>
  pop_assum (fn th => rewrite_tac [th])) >>> HEADGOAL
  (Cases_on `room < ntiles ts w * ntiles ts h + 5`) >>> HEADGOAL
  (`bres ts room w h cs = 9` by fs[bres_def, len_binsn] >> pop_assum (fn th => rewrite_tac [th]) >> simp (pss2 @ [FLOOKUP_UPDATE])) >>> HEADGOAL
  (`o' IN s.memaddrs /\ o' + 8w IN s.memaddrs /\ o' + 16w IN s.memaddrs /\ o' + 24w IN s.memaddrs` by
   (`!q. q < 5 ==> cell o' q IN s.memaddrs` by (rpt strip_tac >> first_x_assum irule >> decide_tac) >>
    pop_assum (fn th => map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [cell_def] (Q.SPEC [QUOTE (Int.toString i)] th))) [0,1,2,3]) >> fs[])) >>> HEADGOAL
  (simp (pss2 @ [FLOOKUP_UPDATE, mem_store_def, mem_stores_def, flatten_def, wordsTheory.word_add_n2w]) >> fs[mem_store_def, mem_stores_def, flatten_def]) >>> HEADGOAL
  (qmatch_goalsub_abbrev_tac `evaluate (While _ _, s with <|locals := LL; memory := MH; clock := CK|>)`) >>> HEADGOAL
  (`LENGTH cs < 4294967296` by (qpat_x_assum `w2n _ = LENGTH cs` (SUBST1_TAC o SYM) >> simp[wordsTheory.w2n_lt |> INST_TYPE [alpha |-> ``:32``] |> SIMP_RULE (srw_ss()) []])) >>> HEADGOAL
  (qspecl_then [`ntiles ts h`, `s with <|locals := LL; memory := MH; clock := CK|>`, `0`] mp_tac
    (Q.INST [`M0` |-> `MH`, `tw` |-> `ntiles ts w`, `th` |-> `ntiles ts h`, `cnt` |-> `LENGTH cs`] row_loop) >> impl_tac) >>> HEADGOAL
  (simp[Abbr `LL`, Abbr `CK`, FLOOKUP_UPDATE, binv_zero] >> rpt conj_tac) >>> HEADGOAL
  (TRY (fs[curk_def] >> NO_TAC) >> TRY (simp[curk_def, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >> NO_TAC) >> TRY (simp[lgk_def, MAX_LIST_def] >> NO_TAC)) >>> HEADGOAL
  (`!j. j < LENGTH wl ==> b + n2w (8 * j) <> o' /\ b + n2w (8 * j) <> o' + 8w /\ b + n2w (8 * j) <> o' + 16w` by
   (rpt strip_tac >> qpat_x_assum `!q j. q < room /\ j < LENGTH wl ==> _` (fn th => map_every (fn i => mp_tac (Q.SPECL [[QUOTE (Int.toString i)], `j`] th)) [0,1,2]) >> fs[cell_def]) >>
   fs[wcells_def, Abbr `MH`, combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (fs[curk_def]) >>> HEADGOAL
  (simp[curk_def, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w]) >>> HEADGOAL
  (simp[lgk_def, MAX_LIST_def]) >>> HEADGOAL
  (`curk ts w h cs (ntiles ts h * ntiles ts w) = LENGTH (binsn ts w h cs) /\ lgk ts w h cs (ntiles ts h * ntiles ts w) = MAX_LIST (MAP LENGTH (blists ts w h cs))` by (once_rewrite_tac [MULT_COMM] >> simp[curk_all, lgk_all]) >>
  qpat_assum `curk _ _ _ _ _ = LENGTH _` (fn th => rewrite_tac [th]) >> qpat_assum `lgk _ _ _ _ _ = MAX_LIST _` (fn th => rewrite_tac [th])) >>> HEADGOAL
  (Cases_on `LENGTH (binsn ts w h cs) <= room`) >>> HEADGOAL
  (`bres ts room w h cs = 0` by fs[bres_def] >> pop_assum (fn th => rewrite_tac [th]) >> qpat_assum `LENGTH (binsn _ _ _ _) <= room` (fn th => rewrite_tac [th]) >> strip_tac) >>> HEADGOAL
  (qpat_x_assum `evaluate (While _ _, _) = _` (fn th => rewrite_tac [th]) >>
  `(s with <|locals := LL; memory := MH; clock := CK|>) with <|locals := lc; clock := ck; memory := M'|> = s with <|locals := lc; memory := M'; clock := ck|>` by simp[panSemTheory.state_component_equality] >>
  pop_assum (fn th => rewrite_tac [th])) >>> HEADGOAL
  (`FLOOKUP lc'' «o» = SOME (ValWord o') /\ FLOOKUP lc'' «k» = SOME (ValWord k)` by
     (qpat_assum `!x. _ ==> FLOOKUP lc'' x = _` (fn th => assume_tac (Q.SPEC `«o»` th) >> assume_tac (Q.SPEC `«k»` th)) >>
      qpat_assum `!x. _ ==> FLOOKUP lc' x = _` (fn th => assume_tac (Q.SPEC `«o»` th) >> assume_tac (Q.SPEC `«k»` th)) >>
      qpat_assum `!x. _ ==> FLOOKUP lc x = _` (fn th => assume_tac (Q.SPEC `«o»` th) >> assume_tac (Q.SPEC `«k»` th)) >>
      fs[Abbr `LL`, FLOOKUP_UPDATE])) >>> HEADGOAL
  (`cell o' (ntiles ts h * ntiles ts w + 4) IN s.memaddrs /\ cell o' (ntiles ts h * ntiles ts w + 4) <> k + 48w /\ cell o' (ntiles ts h * ntiles ts w + 4) <> k + 56w /\
     cell o' 3 <> k + 48w /\ cell o' 3 <> k + 56w /\ o' + 24w IN s.memaddrs` by
     (`LENGTH (binsn ts w h cs) = 5 + ntiles ts w * ntiles ts h + LENGTH (FLAT (blists ts w h cs))` by simp[len_binsn] >>
      `ntiles ts h * ntiles ts w + 4 < room /\ 3 < room` by fs[] >> fs[] >> `o' + 24w = cell o' 3` by simp[cell_def] >> fs[])) >>> HEADGOAL
  (`!a. o' + (n2w a << 3) = cell o' a` by simp[cell_shl] >> simp (pss2 @ [FLOOKUP_UPDATE, mem_store_def, mem_stores_def, flatten_def, wordsTheory.word_add_n2w, wordsTheory.word_mul_n2w, ASSUME ``FLOOKUP lc'' «o» = SOME (ValWord o')``, ASSUME ``FLOOKUP lc'' «k» = SOME (ValWord k)``]) >> fs[]) >>> HEADGOAL
  (`ntiles ts h * ntiles ts w = ntiles ts w * ntiles ts h` by simp[] >> pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> rewrite_tac [th]) >>
  qabbrev_tac `N = ntiles ts w * ntiles ts h`) >>> HEADGOAL
  (`MH = s.memory(|cell o' 2 |-> Word (n2w (ntiles ts h)); cell o' 1 |-> Word (n2w (ntiles ts w)); cell o' 0 |-> Word (n2w ts)|)` by simp[Abbr `MH`, cell_def] >>
  `o' + 24w = cell o' 3` by simp[cell_def] >> pop_assum (fn th => rewrite_tac [th])) >>> HEADGOAL
  (`LENGTH (binsn ts w h cs) = 5 + N + LENGTH (FLAT (blists ts w h cs))` by simp[len_binsn, Abbr `N`] >>
  `LENGTH (FLAT (blists ts w h cs)) = SUM (MAP LENGTH (TAKE N (blists ts w h cs)))` by simp[Abbr `N`, take_all, sum_len_flat] >>
  `!q. q < room ==> q < 2305843009213693952` by fs[] >> `N + 4 < room` by decide_tac) >>> HEADGOAL
  (rpt conj_tac) >>> HEADGOAL
  (qpat_x_assum `binv _ _ _ _ MH M' _` (strip_assume_tac o REWRITE_RULE [binv_def])) >>> HEADGOAL
  (rpt strip_tac >> qpat_assum `!q. q < room ==> x <> cell o' q` (fn th => map_every (fn tm => assume_tac (Q.SPEC tm th)) [`0`, `1`, `2`, `3`, `N + 4`]) >> fs[] >>
  simp[combinTheory.APPLY_UPDATE_THM] >> `M' x = MH x` by (first_x_assum irule >> rpt strip_tac >> fs[]) >> simp[combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (rpt strip_tac >> `q < room /\ q < 2305843009213693952` by fs[] >>
  `cell o' q <> k + 48w /\ cell o' q <> k + 56w` by fs[] >>
  `!i. i < 2305843009213693952 ==> (cell o' i = cell o' q <=> i = q)` by (rpt strip_tac >> irule cell_inj' >> fs[]) >>
  `N + 4 < 2305843009213693952` by decide_tac >>
  simp[combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (`q < 3 \/ q = 3 \/ (4 <= q /\ q < N + 4) \/ q = N + 4 \/ N + 5 <= q` by decide_tac) >>> HEADGOAL
  (qpat_assum `binv _ _ _ _ MH M' _` (strip_assume_tac o REWRITE_RULE [binv_def]) >>
  `M' (cell o' q) = MH (cell o' q)` by (qpat_assum `!x. _ ==> M' x = _` irule >> rpt strip_tac >> `q' < 2305843009213693952` by fs[] >> qpat_x_assum `cell o' q = cell o' q'` (assume_tac o SYM) >> qpat_x_assum `!i. _ ==> (cell o' i = cell o' q <=> _)` (qspec_then `q'` mp_tac) >> fs[]) >>
  `q = 0 \/ q = 1 \/ q = 2` by decide_tac >> fs[combinTheory.APPLY_UPDATE_THM, cell_inj', el_binsn_hdr, hd_binsn] >> fs[]) >>> HEADGOAL
  (fs[el_binsn_hdr]) >>> HEADGOAL
  (qpat_assum `binv _ _ _ _ MH M' _` (strip_assume_tac o REWRITE_RULE [binv_def]) >> `?j. q = j + 4 /\ j < N` by (qexists_tac `q - 4` >> decide_tac) >> fs[] >>
  `j <= ntiles ts w * ntiles ts h` by fs[Abbr `N`] >> fs[el_binsn_off] >> fs[Abbr `N`]) >>> HEADGOAL
  (`EL (N + 4) (binsn ts w h cs) = 5 + N + SUM (MAP LENGTH (TAKE N (blists ts w h cs)))` by (qunabbrev_tac `N` >> irule el_binsn_off >> simp[]) >> fs[]) >>> HEADGOAL
  (qpat_assum `binv _ _ _ _ MH M' _` (strip_assume_tac o REWRITE_RULE [binv_def]) >>
  `?p. q = 5 + N + p /\ p < SUM (MAP LENGTH (TAKE N (blists ts w h cs)))` by (qexists_tac `q - (5 + N)` >> fs[]) >>
  `EL (5 + N + p) (binsn ts w h cs) = EL p (FLAT (blists ts w h cs))` by (qunabbrev_tac `N` >> irule el_binsn_ent >> fs[take_all, sum_len_flat]) >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >> fs[]) >>> HEADGOAL
  (simp[combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (simp[combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (`bres ts room w h cs = 9` by fs[bres_def] >> pop_assum (fn th => rewrite_tac [th]) >> strip_tac >>
  qpat_x_assum `evaluate (While _ _, _) = _` (fn th => rewrite_tac [th]) >> simp[] >> rpt strip_tac >> res_tac >>
  qpat_assum `!q. q < room ==> x <> cell o' q` (fn th => map_every (fn tm => assume_tac (SIMP_RULE (srw_ss()) [cell_def] (Q.SPEC tm th))) [`0`, `1`, `2`]) >>
  fs[Abbr `MH`, combinTheory.APPLY_UPDATE_THM]));
val wbody = rhs (concl fd_pk_bins_body_def);
val bins_lk = prove(``bins_in c ==> FLOOKUP c «bins» = SOME ([(«k», One)], bins_body, One)``,
  rw[bins_in_def] >> first_x_assum irule >> simp[bins_code_def]);
val wgoal = ``core_in s.code /\ bins_in s.code /\ s.locals = FEMPTY |+ («k», ValWord k) /\
  k IN s.memaddrs /\ k + 16w IN s.memaddrs /\ k + 24w IN s.memaddrs /\ k + 32w IN s.memaddrs /\ k + 40w IN s.memaddrs /\
  k + 48w IN s.memaddrs /\ k + 56w IN s.memaddrs /\
  s.memory k = Word b /\ s.memory (k + 16w) = Word (n2w ts) /\ s.memory (k + 24w) = Word o' /\ s.memory (k + 32w) = Word (n2w room) /\
  ts < 4294967296 /\ room < 2 ** 58 /\
  wcells s b wl /\ decode wl = SOME (w, h, cs) /\ LENGTH wl < 4294967296 /\
  (!q. q < room ==> cell o' q IN s.memaddrs) /\ (!q j. q < room /\ j < LENGTH wl ==> cell o' q <> cell b j) /\
  (!q. q < room ==> cell o' q <> k + 40w /\ cell o' q <> k + 48w /\ cell o' q <> k + 56w) /\
  s.clock <> 0 /\
  (0 < ts /\ ts <= 2048 ==> ntiles ts w + ntiles ts h + ((8 * LENGTH cs + 5) * ntiles ts w + 1) * ntiles ts h < s.clock - 1) ==>
  ?s'. evaluate (^wbody, s) = (SOME (Return (ValWord 0w)), s') /\
     s'.memory (k + 40w) = Word (n2w (bres ts room w h cs)) /\
     (!x. (!q. q < room ==> x <> cell o' q) /\ x <> k + 40w /\ x <> k + 48w /\ x <> k + 56w ==> s'.memory x = s.memory x) /\
     (bres ts room w h cs = 0 ==>
        (!q. q < LENGTH (binsn ts w h cs) ==> s'.memory (cell o' q) = Word (n2w (EL q (binsn ts w h cs)))) /\
        s'.memory (k + 48w) = Word (n2w (LENGTH (binsn ts w h cs))) /\
        s'.memory (k + 56w) = Word (n2w (MAX_LIST (MAP LENGTH (blists ts w h cs)))))``;
val pk_bins_correct = prove(``^wgoal``,
  (strip_tac >> imp_res_tac bins_lk >> simp[Once panSemTheory.evaluate_def] >> simp (pss2 @ [FLOOKUP_UPDATE, panSemTheory.lookup_code_def, panSemTheory.shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM])) >>> HEADGOAL
  (qspecl_then [`dec_clock s with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `s` bins_correct) >> impl_tac) >>> HEADGOAL
  (fs[panSemTheory.dec_clock_def, wcells_def]) >>> HEADGOAL
  (strip_tac >> simp[Once panSemTheory.evaluate_def] >>
  simp (pss2 @ [FLOOKUP_UPDATE, panSemTheory.lookup_code_def, panSemTheory.shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM, bins_body_def])) >>> HEADGOAL
  (qpat_assum `evaluate _ = _` (strip_assume_tac o MATCH_MP panPropsTheory.evaluate_invariants) >>
  fs[panSemTheory.dec_clock_def, mem_stores_def, mem_store_def, flatten_def] >>
  simp[combinTheory.APPLY_UPDATE_THM] >> strip_tac >> fs[] >> rpt strip_tac >> fs[combinTheory.APPLY_UPDATE_THM] >>
  `q < room` by (fs[bres_def] >> rfs[]) >> fs[]));

Theorem col_loop = col_loop;
Theorem row_loop = row_loop;
Theorem ceil_loop = ceil_loop;
Theorem bins_binsn = bins_binsn;
Theorem bins_correct = bins_correct;
Theorem fd_pk_bins_correct = pk_bins_correct;
