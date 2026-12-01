(* Binning, specified: bins ts w h cs is the bins buffer of a checked command buffer's commands at tile size ts, the words
   tools/fdtools/bins.py writes, and it is sound bins for the tiled kernel (bins_sound). With fdTile's tiled_correct, a dispatch of the
   tiled kernel on them draws what draw says (tiled_draws). *)
Theory fdBins
Ancestors
  gpuMachine fdSpec fdKernel fdRaster fdTile list rich_list arithmetic
Libs
  wordsLib

val offs_def = Define `offs pc [] = [] /\ offs pc (c :: cs) = pc :: offs (pc + LENGTH (enc c)) cs`;
val ntiles_def = Define `ntiles ts n = (n + ts - 1) DIV ts`;
val tlist_def = Define `tlist ts tw t cs = MAP FST (FILTER (\(q:num, c). touches ts (t MOD tw) (t DIV tw) c) (ZIP (offs 5 cs, cs)))`;
val blists_def = Define `blists ts w h cs = GENLIST (\t. tlist ts (ntiles ts w) t cs) (ntiles ts w * ntiles ts h)`;
val bins_def = Define `bins ts w h cs =
  MAP n2w ([ts; ntiles ts w; ntiles ts h; MAX_LIST (MAP LENGTH (blists ts w h cs))] ++
           GENLIST (\t. 5 + LENGTH (blists ts w h cs) + SUM (MAP LENGTH (TAKE t (blists ts w h cs)))) (LENGTH (blists ts w h cs) + 1) ++
           FLAT (blists ts w h cs)) : word32 list`;
val offs_len = prove(``!cs pc. LENGTH (offs pc cs) = LENGTH cs``, Induct >> simp[offs_def]);
val offs_ok = prove(``!cs pc. cmds_at cw pc cs ==> EVERY (\(q, c). cmd_at cw q c) (ZIP (offs pc cs, cs))``,
  Induct >> simp[offs_def, cmds_at_def] >> rw[] >> fs[cmd_at_def]);
val zip_filter = prove(``!b a. LENGTH a = LENGTH b ==> MAP SND (FILTER (\(q:num, c). P c) (ZIP (a, b))) = FILTER P b``,
  Induct >> Cases_on `a` >> simp[] >> rw[]);
val el_flat = prove(``!ls t j. t < LENGTH ls /\ j < LENGTH (EL t ls) ==> EL (SUM (MAP LENGTH (TAKE t ls)) + j) (FLAT ls) = EL j (EL t ls)``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[EL_APPEND1] >> strip_tac >>
  `LENGTH h + SUM (MAP LENGTH (TAKE n ls)) + j = (SUM (MAP LENGTH (TAKE n ls)) + j) + LENGTH h` by decide_tac >>
  pop_assum SUBST1_TAC >> `LENGTH h <= SUM (MAP LENGTH (TAKE n ls)) + j + LENGTH h` by decide_tac >>
  simp[EL_APPEND2] >> first_x_assum (qspecl_then [`n`, `j`] mp_tac) >> simp[]);
val sum_take_suc = prove(``!ls t. t < LENGTH ls ==> SUM (MAP LENGTH (TAKE (t + 1) ls)) = SUM (MAP LENGTH (TAKE t ls)) + LENGTH (EL t ls)``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[ADD1] >> strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> simp[ADD1]);
val sum_take_le = prove(``!ls t. SUM (MAP LENGTH (TAKE t ls)) <= LENGTH (FLAT ls)``,
  Induct >> simp[] >> rpt gen_tac >> Cases_on `t` >> simp[] >> first_x_assum (qspec_then `n` mp_tac) >> simp[]);

val ntiles_le = prove(``0 < ts ==> ntiles ts n <= n``,
  rw[ntiles_def, DIV_LE_X] >> Cases_on `ts` >> fs[MULT_CLAUSES] >> decide_tac);
val tile_lt = prove(``0 < ts /\ p < n ==> p DIV ts < ntiles ts n``,
  rw[ntiles_def, X_LT_DIV] >>
  `(p DIV ts) * ts <= p` by (qspec_then `ts` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `p` mp_tac) >> decide_tac) >>
  fs[RIGHT_ADD_DISTRIB] >> decide_tac);
val idx_lt = prove(``a < th /\ (b:num) < tw ==> a * tw + b < th * tw``,
  strip_tac >> `a + 1 <= th` by decide_tac >> `(a + 1) * tw <= th * tw` by metis_tac[LESS_MONO_MULT] >>
  `(a + 1) * tw = a * tw + tw` by simp[RIGHT_ADD_DISTRIB] >> decide_tac);

val el4 = prove(``!n a b c d (r : word32 list). EL (n + 4) (a :: b :: c :: d :: r) = EL n r``,
  rpt gen_tac >> `n + 4 = SUC (SUC (SUC (SUC n)))` by decide_tac >> asm_rewrite_tac [EL, TL]);
val bins_off = prove(``t <= LENGTH (blists ts w h cs) ==>
   EL (t + 4) (bins ts w h cs) = n2w (5 + LENGTH (blists ts w h cs) + SUM (MAP LENGTH (TAKE t (blists ts w h cs))))``,
  strip_tac >> rewrite_tac [bins_def, MAP_APPEND, MAP, APPEND, el4] >>
  `t < LENGTH (MAP n2w (GENLIST (\t. 5 + LENGTH (blists ts w h cs) + SUM (MAP LENGTH (TAKE t (blists ts w h cs)))) (LENGTH (blists ts w h cs) + 1)) : word32 list)` by simp[] >>
  simp[EL_APPEND1, EL_MAP, EL_GENLIST]);
val bins_ent = prove(``k < LENGTH (FLAT (blists ts w h cs)) ==>
   EL (5 + LENGTH (blists ts w h cs) + k) (bins ts w h cs) = n2w (EL k (FLAT (blists ts w h cs)))``,
  strip_tac >> `5 + LENGTH (blists ts w h cs) + k = (LENGTH (blists ts w h cs) + 1 + k) + 4` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac [bins_def, MAP_APPEND, MAP, APPEND, el4] >>
  `LENGTH (MAP n2w (GENLIST (\t. 5 + LENGTH (blists ts w h cs) + SUM (MAP LENGTH (TAKE t (blists ts w h cs)))) (LENGTH (blists ts w h cs) + 1)) : word32 list) <= LENGTH (blists ts w h cs) + 1 + k` by simp[] >>
  simp[EL_APPEND2, EL_MAP]);

val bins_sound = prove(``decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ 0 < ts /\ ts <= 2048 /\
  MAX_LIST (MAP LENGTH (blists ts w h cs)) <= L /\ LENGTH (bins ts w h cs) + L < 4294967296 ==>
  bins_ok ts (ntiles ts w) (bins ts w h cs) L cw w h cs``,
  (strip_tac >> drule decode_facts >> strip_tac >>
  qabbrev_tac `tw = ntiles ts w` >> qabbrev_tac `th = ntiles ts h` >> qabbrev_tac `ls = blists ts w h cs` >>
  `LENGTH ls = tw * th` by simp[Abbr `ls`, Abbr `tw`, Abbr `th`, blists_def] >>
  `LENGTH (bins ts w h cs) = 5 + tw * th + LENGTH (FLAT ls)` by simp[bins_def, Abbr `ls`, Abbr `tw`, Abbr `th`] >>
  `tw <= w /\ th <= h` by (unabbrev_all_tac >> simp[ntiles_le]) >>
  simp[bins_ok_def] >> rpt conj_tac >> TRY (simp[bins_def] >> NO_TAC) >> TRY decide_tac) >>
  (rpt strip_tac >> rewrite_tac[tile_ok_def] >>
  `px DIV ts < tw /\ py DIV ts < th` by simp[Abbr `tw`, Abbr `th`, tile_lt] >>
  qabbrev_tac `t = tidx ts tw px py` >>
  `t < tw * th` by (qunabbrev_tac `t` >> rewrite_tac[tidx_def] >> metis_tac[idx_lt, MULT_COMM]) >>
  `0 < tw` by decide_tac >>
  `t MOD tw = px DIV ts /\ t DIV tw = py DIV ts` by (qunabbrev_tac `t` >> rewrite_tac[tidx_def] >> metis_tac[DIV_MULT, MOD_MULT]) >>
  qabbrev_tac `ps = FILTER (\(q:num, c). touches ts (px DIV ts) (py DIV ts) c) (ZIP (offs 5 cs, cs))` >>
  `EL t ls = MAP FST ps` by (simp[Abbr `ls`, blists_def, EL_GENLIST, tlist_def, Abbr `ps`] >> fs[Abbr `tw`, Abbr `th`]) >>
  `MAP SND ps = FILTER (touches ts (px DIV ts) (py DIV ts)) cs` by (simp[Abbr `ps`] >> irule zip_filter >> simp[offs_len]) >>
  `EVERY (\(q, c). cmd_at cw q c) ps` by (simp[Abbr `ps`] >> irule EVERY_FILTER_IMP >> metis_tac[offs_ok]) >>
  qabbrev_tac `lo = 5 + tw * th + SUM (MAP LENGTH (TAKE t ls))` >>
  `t <= LENGTH ls /\ t + 1 <= LENGTH ls` by decide_tac >>
  `EL (t + 4) (bins ts w h cs) = n2w lo` by (qspecl_then [] mp_tac (Q.INST [] bins_off) >> fs[Abbr `lo`, Abbr `ls`]) >>
  `EL (t + 5) (bins ts w h cs) = n2w (lo + LENGTH (EL t ls))` by
     (`t + 5 = (t + 1) + 4` by decide_tac >> pop_assum SUBST1_TAC >> mp_tac (Q.INST [`t` |-> `t + 1`] bins_off) >>
      fs[Abbr `lo`, Abbr `ls`] >> strip_tac >> fs[sum_take_suc]) >>
  `SUM (MAP LENGTH (TAKE (t + 1) ls)) <= LENGTH (FLAT ls)` by simp[sum_take_le] >>
  `lo + LENGTH (EL t ls) = 5 + tw * th + SUM (MAP LENGTH (TAKE (t + 1) ls))` by simp[Abbr `lo`, sum_take_suc] >>
  `LENGTH (EL t ls) <= MAX_LIST (MAP LENGTH ls)` by
     (irule MAX_LIST_PROPERTY >> simp[MEM_MAP] >> qexists_tac `EL t ls` >> simp[MEM_EL] >> qexists_tac `t` >> simp[]) >>
  qexistsl_tac [`lo`, `lo + LENGTH (EL t ls)`, `MAP SND ps`] >> simp[]) >>
  (`!k. k < LENGTH (FLAT ls) ==> EL (5 + LENGTH ls + k) (bins ts w h cs) = n2w (EL k (FLAT ls))` by
     (qunabbrev_tac `ls` >> simp[bins_ent]) >>
  rpt conj_tac)
  >- (`LENGTH (EL t ls) = LENGTH ps` by simp[] >> decide_tac)
  >- (rpt strip_tac >>
      `cmd_at cw (FST (EL j ps)) (SND (EL j ps))` by
         (qpat_x_assum `EVERY _ ps` (mp_tac o REWRITE_RULE [EVERY_EL]) >> disch_then (qspec_then `j` mp_tac) >>
          Cases_on `EL j ps` >> fs[]) >>
      `EL j (FILTER (touches ts (px DIV ts) (py DIV ts)) cs) = SND (EL j ps)` by
         (qpat_x_assum `MAP SND ps = _` (SUBST1_TAC o SYM) >> simp[EL_MAP]) >>
      `j < LENGTH (EL t ls)` by simp[] >>
      `SUM (MAP LENGTH (TAKE (t + 1) ls)) = SUM (MAP LENGTH (TAKE t ls)) + LENGTH (EL t ls)` by (irule sum_take_suc >> decide_tac) >>
      `SUM (MAP LENGTH (TAKE t ls)) + j < LENGTH (FLAT ls)` by decide_tac >>
      `j + lo = 5 + LENGTH ls + (SUM (MAP LENGTH (TAKE t ls)) + j)` by fs[Abbr `lo`] >>
      `EL (SUM (MAP LENGTH (TAKE t ls)) + j) (FLAT ls) = FST (EL j ps)` by
         (`t < LENGTH ls` by decide_tac >> simp[el_flat, EL_MAP]) >>
      `FST (EL j ps) < 4294967296` by (fs[cmd_at_def] >> decide_tac) >>
      `EL (j + lo) (bins ts w h cs) = n2w (FST (EL j ps))` by
         (qpat_x_assum `j + lo = _` SUBST1_TAC >> qpat_x_assum `!k. k < LENGTH (FLAT ls) ==> _` (qspec_then `SUM (MAP LENGTH (TAKE t ls)) + j` mp_tac) >>
          impl_tac >- decide_tac >> disch_then SUBST1_TAC >> asm_rewrite_tac []) >>
      `w2n (n2w (FST (EL j ps)) : word32) = FST (EL j ps)` by fs[wordsTheory.w2n_n2w] >>
      asm_rewrite_tac [])
  >> (rw[] >> TRY (irule pixel_filter >> simp[] >> NO_TAC) >> fs[srcs_ok_def] >> irule listTheory.EVERY_FILTER_IMP >> simp[]));

Theorem bins_sound = bins_sound;

(* The tiled kernel, on the bins of its commands, draws what the specification says. *)
Theorem tiled_draws:
  decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ 0 < ts /\ ts <= 2048 /\
  L = MAX_LIST (MAP LENGTH (blists ts w h cs)) /\ LENGTH (bins ts w h cs) + L < 4294967296 /\
  hc < LENGTH bufs /\ hi < LENGTH bufs /\ hb < LENGTH bufs /\ hc <> hi /\ hb <> hi /\
  hs < LENGTH bufs /\ hs <> hi /\ LENGTH (EL hs bufs) < 4294967296 /\ srcs_ok (LENGTH (EL hs bufs)) cs /\
  EL hc bufs = cw /\ EL hb bufs = bins ts w h cs /\ LENGTH (EL hi bufs) = w * h /\
  0 < gs /\ w * h <= ngroups * gs /\ ngroups * gs < 4294967296 ==>
  dispatch tiled_kernel bufs [hc; hi; hs; hb] [L; 255] ngroups gs = LUPDATE (draw (EL hs bufs) w h cs (EL hi bufs)) hi bufs
Proof
  strip_tac >> mp_tac (Q.INST [`bw` |-> `bins ts w h cs`, `tw` |-> `ntiles ts w`] tiled_correct) >>
  impl_tac >- (fs[] >> irule bins_sound >> fs[]) >> simp[]
QED
