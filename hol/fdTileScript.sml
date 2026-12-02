(* The tiled kernel against the specification. A command that cannot touch a pixel's tile leaves that pixel as it was (skip, through
   covers_box: a pixel centre a triangle covers lies in its bounding box), so a pixel drawn from its tile's list is drawn as from all
   the commands (pixel_filter). The tiled kernel runs raster's step over the list a bins buffer names, so a dispatch of it, on bins that
   name for every pixel's tile such a list (bins_ok), draws what draw says (tiled_correct). *)
Theory fdTile
Ancestors
  gpuMachine gpuSweep fdSpec fdKernel fdRun fdGrad fdRaster list rich_list arithmetic integer integer_word
Libs
  wordsLib blastLib intLib


val sum3 = prove(``edge (x0:int) y0 x1 y1 cx cy + edge x1 y1 x2 y2 cx cy + edge x2 y2 x0 y0 cx cy = edge x0 y0 x1 y1 x2 y2``,
  rewrite_tac[edge_def] >> INT_RING_TAC);
val bary = prove(``x0 * edge x1 y1 x2 y2 cx cy + x1 * edge x2 y2 x0 y0 cx cy + x2 * edge (x0:int) y0 x1 y1 cx cy = cx * edge x0 y0 x1 y1 x2 y2``,
  rewrite_tac[edge_def] >> INT_RING_TAC);
val bary_y = prove(``y0 * edge x1 y1 x2 y2 cx cy + y1 * edge x2 y2 x0 y0 cx cy + y2 * edge (x0:int) y0 x1 y1 cx cy = cy * edge x0 y0 x1 y1 x2 y2``,
  rewrite_tac[edge_def] >> INT_RING_TAC);

val LT_MUL = REWRITE_RULE [INT_0] INT_LT_MUL; val LE_MUL = REWRITE_RULE [INT_0] INT_LE_MUL; val LE_ADD = REWRITE_RULE [INT_0] INT_LE_ADD;
val SUB_LE = REWRITE_RULE [INT_0] INT_SUB_LE; val LE_NEG = REWRITE_RULE [INT_0] INT_LE_NEG;
val inside_ge = prove(``inside ax ay bx by px py ==> 0 <= edge ax ay bx by px py``,
  rw[inside_def] >> intLib.ARITH_TAC);
val pos_cancel = prove(``0 < (a:int) /\ 0 <= x * a ==> 0 <= x``,
  rpt strip_tac >> CCONTR_TAC >>
  `0 < -x` by metis_tac[intLib.ARITH_PROVE ``~(0 <= (x:int)) ==> 0 < -x``] >>
  `0 < (-x) * a` by metis_tac[LT_MUL] >> `(-x) * a = -(x * a)` by INT_RING_TAC >>
  metis_tac[intLib.ARITH_PROVE ``!y:int. 0 <= y ==> ~(0 < -y)``]);
val weighted = prove(``0 < (a:int) /\ 0 <= e1 /\ 0 <= e2 /\ 0 <= e3 /\ e1 + e2 + e3 = a /\ x0 * e1 + x1 * e2 + x2 * e3 = c * a /\
   x0 <= M /\ x1 <= M /\ x2 <= M ==> c <= M``,
  strip_tac >>
  `0 <= M - x0 /\ 0 <= M - x1 /\ 0 <= M - x2` by metis_tac[SUB_LE] >>
  `0 <= (M - x0) * e1 + (M - x1) * e2 + (M - x2) * e3` by metis_tac[LE_ADD, LE_MUL] >>
  `(M - x0) * e1 + (M - x1) * e2 + (M - x2) * e3 = M * (e1 + e2 + e3) - (x0 * e1 + x1 * e2 + x2 * e3)` by INT_RING_TAC >>
  `M * (e1 + e2 + e3) - (x0 * e1 + x1 * e2 + x2 * e3) = (M - c) * a` by (asm_rewrite_tac[] >> INT_RING_TAC) >>
  `0 <= M - c` by metis_tac[pos_cancel] >> metis_tac[SUB_LE]);
val weighted_lo = prove(``0 < (a:int) /\ 0 <= e1 /\ 0 <= e2 /\ 0 <= e3 /\ e1 + e2 + e3 = a /\ x0 * e1 + x1 * e2 + x2 * e3 = c * a /\
   m <= x0 /\ m <= x1 /\ m <= x2 ==> m <= c``,
  strip_tac >> qspecl_then [`a`, `e1`, `e2`, `e3`, `-x0`, `-x1`, `-x2`, `-c`, `-m`] mp_tac (Q.GENL [`a`, `e1`, `e2`, `e3`, `x0`, `x1`, `x2`, `c`, `M`] weighted) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (metis_tac[LE_NEG]) >>
    `-x0 * e1 + -x1 * e2 + -x2 * e3 = -(x0 * e1 + x1 * e2 + x2 * e3) /\ -c * a = -(c * a)` by (conj_tac >> INT_RING_TAC) >> simp[]) >>
  metis_tac[LE_NEG]);
(* Inside all three edges of a positively wound triangle: within its bounding box. *)
val box_pos = prove(``0 < edge x0 y0 x1 y1 x2 y2 /\ inside x0 y0 x1 y1 cx cy /\ inside x1 y1 x2 y2 cx cy /\ inside x2 y2 x0 y0 cx cy ==>
   (x0 <= cx \/ x1 <= cx \/ x2 <= cx) /\ (cx <= x0 \/ cx <= x1 \/ cx <= x2) /\
   (y0 <= cy \/ y1 <= cy \/ y2 <= cy) /\ (cy <= y0 \/ cy <= y1 \/ cy <= y2)``,
  strip_tac >> imp_res_tac inside_ge >>
  `edge x1 y1 x2 y2 cx cy + edge x2 y2 x0 y0 cx cy + edge (x0:int) y0 x1 y1 cx cy = edge x0 y0 x1 y1 x2 y2` by (rewrite_tac[edge_def] >> INT_RING_TAC) >>
  `x0 * edge x1 y1 x2 y2 cx cy + x1 * edge x2 y2 x0 y0 cx cy + x2 * edge (x0:int) y0 x1 y1 cx cy = cx * edge x0 y0 x1 y1 x2 y2` by (rewrite_tac[edge_def] >> INT_RING_TAC) >>
  `y0 * edge x1 y1 x2 y2 cx cy + y1 * edge x2 y2 x0 y0 cx cy + y2 * edge (x0:int) y0 x1 y1 cx cy = cy * edge x0 y0 x1 y1 x2 y2` by (rewrite_tac[edge_def] >> INT_RING_TAC) >>
  `0 < edge x0 y0 x1 y1 x2 y2` by fs[] >>
  qabbrev_tac `A = edge x0 y0 x1 y1 x2 y2` >> qabbrev_tac `E1 = edge x1 y1 x2 y2 cx cy` >>
  qabbrev_tac `E2 = edge x2 y2 x0 y0 cx cy` >> qabbrev_tac `E3 = edge x0 y0 x1 y1 cx cy` >>
  rpt conj_tac >> CCONTR_TAC >> fs[intLib.ARITH_PROVE ``~(a <= b) <=> b + 1 <= (a:int)``] >>
  `!a b:int. a + 1 <= b ==> a <= b - 1` by intLib.ARITH_TAC >| [
    `cx + 1 <= cx` by (irule (Q.GENL [`a`, `e1`, `e2`, `e3`, `x0`, `x1`, `x2`, `c`, `m`] weighted_lo) >> metis_tac[]),
    `cx <= cx - 1` by (irule (Q.GENL [`a`, `e1`, `e2`, `e3`, `x0`, `x1`, `x2`, `c`, `M`] weighted) >> metis_tac[]),
    `cy + 1 <= cy` by (irule (Q.GENL [`a`, `e1`, `e2`, `e3`, `x0`, `x1`, `x2`, `c`, `m`] weighted_lo) >> metis_tac[]),
    `cy <= cy - 1` by (irule (Q.GENL [`a`, `e1`, `e2`, `e3`, `x0`, `x1`, `x2`, `c`, `M`] weighted) >> metis_tac[])] >>
  intLib.ARITH_TAC);

val covers_box = prove(``covers (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) px py ==>
   (x0 <= 16 * px + 8 \/ x1 <= 16 * px + 8 \/ x2 <= 16 * px + 8) /\ (16 * px + 8 <= x0 \/ 16 * px + 8 <= x1 \/ 16 * px + 8 <= x2) /\
   (y0 <= 16 * py + 8 \/ y1 <= 16 * py + 8 \/ y2 <= 16 * py + 8) /\ (16 * py + 8 <= y0 \/ 16 * py + 8 <= y1 \/ 16 * py + 8 <= y2)``,
  strip_tac >> fs[covers_def, LET_THM] >> Cases_on `0 < edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)` >> fs[]
  >- (drule_all box_pos >> simp[INT_OF_NUM_LE])
  >> `0 < edge (&x0) (&y0) (&x2) (&y2) (&x1) (&y1)` by
       (`edge (&x0) (&y0) (&x2) (&y2) (&x1) (&y1) = -edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)` by (rewrite_tac[edge_def] >> INT_RING_TAC) >>
        pop_assum SUBST1_TAC >> metis_tac[intLib.ARITH_PROVE ``!a:int. a <> 0 /\ ~(0 < a) ==> 0 < -a``]) >>
  drule_all box_pos >> simp[INT_OF_NUM_LE] >> metis_tac[]);
val touches_def = Define `
  touches ts tx ty (Clear c) = T /\
  touches ts tx ty (Blend m) = T /\
  touches ts tx ty (Rect x0 y0 x1 y1 c) = (x0 < (tx + 1) * ts /\ tx * ts < x1 /\ y0 < (ty + 1) * ts /\ ty * ts < y1) /\
  touches ts tx ty (Tri x0 y0 x1 y1 x2 y2 c) =
    (MIN x0 (MIN x1 x2) <= 16 * ((tx + 1) * ts - 1) + 8 /\ 16 * (tx * ts) + 8 <= MAX x0 (MAX x1 x2) /\
     MIN y0 (MIN y1 y2) <= 16 * ((ty + 1) * ts - 1) + 8 /\ 16 * (ty * ts) + 8 <= MAX y0 (MAX y1 y2)) /\
  touches ts tx ty (Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa) =
    (dx0 < (tx + 1) * ts /\ tx * ts < dx1 /\ dy0 < (ty + 1) * ts /\ ty * ts < dy1) /\
  touches ts tx ty (Glyph off st gx gy gw gh dx dy c) =
    (dx < (tx + 1) * ts /\ tx * ts < dx + gw /\ dy < (ty + 1) * ts /\ ty * ts < dy + gh) /\
  touches ts tx ty (Paint k off n a b c d toff tn) = T /\
  touches ts tx ty (Clip x0 y0 x1 y1) = T`;
val in_tile = prove(``0 < ts ==> (p DIV ts) * ts <= p /\ p < (p DIV ts + 1) * ts /\ p <= (p DIV ts + 1) * ts - 1``,
  strip_tac >> qspec_then `ts` mp_tac arithmeticTheory.DIVISION >> simp[] >> disch_then (qspec_then `p` strip_assume_tac) >>
  `p MOD ts < ts` by simp[] >> rpt conj_tac >> decide_tac);
val skip = prove(``0 < ts /\ ~touches ts (px DIV ts) (py DIV ts) c ==> cstep src px py (p, m, g) c = (p, m, g)``,
  strip_tac >> mp_tac (Q.INST [`p` |-> `px`] in_tile) >> mp_tac (Q.INST [`p` |-> `py`] in_tile) >> asm_rewrite_tac[] >> rpt strip_tac >>
  PairCases_on `g` >> Cases_on `c` >> fs[touches_def, cstep_def] >> rw[] >> TRY decide_tac >>
  rename1 `covers (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) px py` >> drule covers_box >> strip_tac >>
  fs[arithmeticTheory.MIN_DEF, arithmeticTheory.MAX_DEF] >> rw[] >> fs[] >> rpt (qpat_x_assum `_ \/ _` mp_tac) >> rw[] >> decide_tac);
val fold_filter = prove(``!cs st. 0 < ts ==>
   FOLDL (cstep src px py) st (FILTER (touches ts (px DIV ts) (py DIV ts)) cs) = FOLDL (cstep src px py) st cs``,
  Induct >> rw[] >> PairCases_on `st` >> metis_tac[skip]);
val pixel_filter = prove(``0 < ts ==> pixel src (FILTER (touches ts (px DIV ts) (py DIV ts)) cs) px py p = pixel src cs px py p``,
  rw[pixel_def, fold_filter]);

val evc = TOP_DEPTH_CONV (fn t => if is_comb t andalso null (free_vars t) andalso
                                      (type_of t = ``:num`` orelse type_of t = ``:bool``) andalso
                                      not (numSyntax.is_numeral t) then CHANGED_CONV EVAL t else NO_CONV t);
val kss = std_ss ++ simpLib.rewrites (#rewrs (TypeBase.simpls_of ``:thread``));
val run_rw = [bexec_def, eval_def, binop_def, setreg_def, combinTheory.APPLY_UPDATE_THM, gpuMachineTheory.thread_component_equality,
              LET_THM, pairTheory.UNCURRY_DEF];
val cmd_at_def = Define `cmd_at cw pc c <=> cmd_ok c /\ pc + LENGTH (enc c) <= LENGTH cw /\
  !i. i < LENGTH (enc c) ==> EL (pc + i) cw = EL i (enc c)`;
val binbuf_def = Define `binbuf env (m : aloc -> word32) (bw : word32 list) <=>
  3 < LENGTH env.handles /\ env.sizes (EL 3 env.handles) = LENGTH bw /\ LENGTH bw < 4294967296 /\
  !i. i < LENGTH bw ==> m (G (EL 3 env.handles) i) = EL i bw`;
val tbody_def = Define `tbody = If (Bin ULt (Bin IAdd (Reg 26) (Reg 22)) (Reg 27)) (Seq (Load 5 (Buf 3) (Bin IAdd (Reg 26) (Reg 22))) rk_step) Skip`;
val titer_skip = prove(``th.regs 26 = n2w lo /\ th.regs 27 = n2w hi /\ hi <= lo + i /\ lo + i < 4294967296 /\ hi < 4294967296 ==>
   bexec tbody env (setreg 22 (n2w i) th) m = (setreg 22 (n2w i) th, m)``,
  strip_tac >> simp_tac kss ([tbody_def, wordsTheory.word_add_n2w] @ run_rw) >> asm_simp_tac kss [setreg_def, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, lo_w, b2w_ne] >>
  simp[]);
val titer_step = prove(``cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) [c] /\ binbuf env m bw /\ pixst th px py pc p mode /\
   gst th src g /\ bound env 1 = 255 /\ th.regs 26 = n2w lo /\ th.regs 27 = n2w hi /\
   px < 2048 /\ py < 2048 /\ mode <= 1 /\ lo + i < hi /\ hi <= LENGTH bw /\ cmd_at cw (w2n (EL (lo + i) bw)) c ==>
   ?r'. bexec tbody env (setreg 22 (n2w i) th) m = (th with regs := r', m) /\
        pixst (th with regs := r') px py (w2n (EL (lo + i) bw) + LENGTH (enc c)) (FST (cstep src px py (p, mode, g) c))
          (FST (SND (cstep src px py (p, mode, g) c))) /\ gst (th with regs := r') src (SND (SND (cstep src px py (p, mode, g) c))) /\
        r' 22 = n2w i /\ !r. 18 < r /\ r < 28 /\ r <> 22 ==> r' r = th.regs r``,
  strip_tac >> `lo + i < 4294967296 /\ hi < 4294967296 /\ lo + i < LENGTH bw` by fs[binbuf_def] >>
  qabbrev_tac `th1 = setreg 5 (EL (lo + i) bw) (setreg 22 (n2w i) th)` >>
  `bexec tbody env (setreg 22 (n2w i) th) m = bexec rk_step env th1 m` by
    (simp_tac kss ([tbody_def, wordsTheory.word_add_n2w] @ run_rw) >>
     asm_simp_tac kss [setreg_def, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, lo_w, b2w_ne, resolve_def] >>
     fs[binbuf_def, Abbr `th1`, setreg_def]) >>
  pop_assum SUBST1_TAC >>
  `pixst th1 px py (w2n (EL (lo + i) bw)) p mode` by fs[Abbr `th1`, pixst_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >>
  `gst th1 src g` by simp[Abbr `th1`, gst_setreg] >>
  mp_tac (Q.INST [`th` |-> `th1`, `pc` |-> `w2n (EL (lo + i) (bw : word32 list))`] step_run) >> impl_tac >- (fs[cmd_at_def] >> NO_TAC) >> strip_tac >>
  `th1 with regs := r' = th with regs := r'` by simp[Abbr `th1`, setreg_def, gpuMachineTheory.thread_component_equality] >>
  qexists_tac `r'` >> fs[] >> `th1.regs 22 = n2w i /\ !r. 18 < r /\ r < 28 /\ r <> 22 ==> th1.regs r = th.regs r` by
    simp[Abbr `th1`, setreg_def, combinTheory.APPLY_UPDATE_THM] >>
  fs[] >> rpt strip_tac >> res_tac >> fs[]);

val liter_add = prove(``!a b i st. liter r f (a + b) i st = liter r f b (i + a) (liter r f a i st)``,
  Induct >- simp[liter_def] >> rpt gen_tac >> PairCases_on `st` >>
  `SUC a + b = SUC (a + b) /\ i + SUC a = (i + 1) + a` by decide_tac >> asm_rewrite_tac [liter_def]);
val tloop_skips = prove(``!k i th. th.regs 26 = n2w lo /\ th.regs 27 = n2w hi /\ hi <= lo + i /\ lo + i + k < 4294967296 /\ hi < 4294967296 ==>
   ?r'. liter 22 (\(th, m). bexec tbody env th m) k i (th, m) = (th with regs := r', m) /\ !r. r <> 22 ==> r' r = th.regs r``,
  Induct >- (rw[liter_def] >> qexists_tac `th.regs` >> simp[gpuMachineTheory.thread_component_equality]) >>
  rw[liter_def] >> `bexec tbody env (setreg 22 (n2w i) th) m = (setreg 22 (n2w i) th, m)` by (mp_tac titer_skip >> fs[]) >>
  simp[] >> first_x_assum (qspecl_then [`i + 1`, `setreg 22 (n2w i) th`] mp_tac) >>
  impl_tac >- simp[setreg_def, combinTheory.APPLY_UPDATE_THM] >> strip_tac >> qexists_tac `r'` >>
  fs[setreg_def, gpuMachineTheory.thread_component_equality, combinTheory.APPLY_UPDATE_THM]);
val tloop_steps = prove(``!k i th pc p mode g. cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) sel /\ binbuf env m bw /\ pixst th px py pc p mode /\
   gst th src g /\ bound env 1 = 255 /\ th.regs 26 = n2w lo /\
   th.regs 27 = n2w hi /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ lo <= hi /\ hi <= LENGTH bw /\ i + k = hi - lo /\
   LENGTH sel = hi - lo /\ (!j. j < hi - lo ==> cmd_at cw (w2n (EL (lo + j) bw)) (EL j sel)) ==>
   ?r' pc'. liter 22 (\(th, m). bexec tbody env th m) k i (th, m) = (th with regs := r', m) /\
     pixst (th with regs := r') px py pc' (FST (FOLDL (cstep src px py) (p, mode, g) (DROP i sel)))
       (FST (SND (FOLDL (cstep src px py) (p, mode, g) (DROP i sel)))) /\
     gst (th with regs := r') src (SND (SND (FOLDL (cstep src px py) (p, mode, g) (DROP i sel)))) /\
     !r. 18 < r /\ r < 28 /\ r <> 22 ==> r' r = th.regs r``,
  Induct
  >- (rpt strip_tac >> `DROP i sel = []` by (irule listTheory.DROP_LENGTH_TOO_LONG >> decide_tac) >> simp[liter_def] >>
      qexists_tac `th.regs` >> qexists_tac `pc` >>
      `th with regs := th.regs = th` by simp[gpuMachineTheory.thread_component_equality] >> simp[]) >>
  rpt strip_tac >> `i < hi - lo /\ lo + i < hi` by decide_tac >>
  `DROP i sel = EL i sel :: DROP (i + 1) sel` by simp[rich_listTheory.DROP_EL_CONS] >>
  first_assum (qspec_then `i` mp_tac) >> impl_tac >- fs[] >> strip_tac >>
  `srcs_ok (LENGTH src) [EL i sel]` by (fs[srcs_ok_def, listTheory.EVERY_EL] >> first_x_assum irule >> decide_tac) >>
  mp_tac (Q.INST [`c` |-> `EL i (sel : cmd list)`] titer_step) >> impl_tac >- (fs[] >> metis_tac[]) >> strip_tac >>
  `FST (SND (cstep src px py (p, mode, g) (EL i sel))) <= 1` by (irule cstep_mode >> fs[cmd_at_def]) >>
  `(FST (cstep src px py (p, mode, g) (EL i sel)), FST (SND (cstep src px py (p, mode, g) (EL i sel))), SND (SND (cstep src px py (p, mode, g) (EL i sel)))) =
     cstep src px py (p, mode, g) (EL i sel)` by simp[] >>
  simp[liter_def] >>
  first_x_assum (qspecl_then [`i + 1`, `th with regs := r'`, `w2n (EL (lo + i) bw) + LENGTH (enc (EL i sel))`,
                               `FST (cstep src px py (p, mode, g) (EL i sel))`, `FST (SND (cstep src px py (p, mode, g) (EL i sel)))`,
                               `SND (SND (cstep src px py (p, mode, g) (EL i sel)))`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >> qexists_tac `r''` >> qexists_tac `pc'` >> fs[] >>
  `th with <|regs := r'; regs := r''|> = th with regs := r''` by simp[gpuMachineTheory.thread_component_equality] >> fs[]);

val tidx_def = Define `tidx ts tw px py = (py DIV ts) * tw + px DIV ts`;
val tile_ok_def = Define `tile_ok ts tw cw (bw : word32 list) L px py cs <=>
  ?lo hi sel. tidx ts tw px py + 5 < LENGTH bw /\ EL (tidx ts tw px py + 4) bw = n2w lo /\ EL (tidx ts tw px py + 5) bw = n2w hi /\
    lo <= hi /\ hi <= LENGTH bw /\ hi - lo <= L /\ LENGTH sel = hi - lo /\
    (!j. j < hi - lo ==> cmd_at cw (w2n (EL (lo + j) bw)) (EL j sel)) /\ (!l. srcs_ok l cs ==> srcs_ok l sel) /\
    !src p. pixel src sel px py p = pixel src cs px py p`;
val bins_ok_def = Define `bins_ok ts tw (bw : word32 list) L cw w h cs <=>
  0 < ts /\ ts < 4294967296 /\ tw < 4294967296 /\ 2 <= LENGTH bw /\ EL 0 bw = n2w ts /\ EL 1 bw = n2w tw /\
  LENGTH bw + L < 4294967296 /\ !px py. px < w /\ py < h ==> tile_ok ts tw cw bw L px py cs`;
val tiled_fold = prove(``tiled = Seq (Set 19 GlobalId) (Seq (Load 20 (Buf 0) (Const 3w)) (Seq (Load 21 (Buf 0) (Const 4w))
  (If (Bin ULt (Reg 19) (Bin IMul (Reg 20) (Reg 21)))
    (Seq (Set 10 (Bin URem (Reg 19) (Reg 20))) (Seq (Set 11 (Bin UDiv (Reg 19) (Reg 20)))
     (Seq (Set 17 (Bin IAdd (Bin IMul (Reg 10) (Const 16w)) (Const 8w))) (Seq (Set 16 (Bin IAdd (Bin IMul (Reg 11) (Const 16w)) (Const 8w)))
      (Seq (Load 3 (Buf 1) (Reg 19)) (Seq (Set 4 (Const 0w)) (Seq (Set 52 (Const 0w)) (Seq (Set 85 (Const 1w)) (Seq (Load 23 (Buf 3) (Const 0w)) (Seq (Load 24 (Buf 3) (Const 1w))
       (Seq (Set 25 (Bin IAdd (Bin IMul (Bin UDiv (Reg 11) (Reg 23)) (Reg 24)) (Bin UDiv (Reg 10) (Reg 23))))
        (Seq (Load 26 (Buf 3) (Bin IAdd (Reg 25) (Const 4w))) (Seq (Load 27 (Buf 3) (Bin IAdd (Reg 25) (Const 5w)))
         (Seq (Loop 22 0 tbody) (Store (Buf 1) (Reg 19) (Reg 3))))))))))))))))
    Skip)))``, rewrite_tac[tiled_def, tbody_def]);

val run_rw3 = wordsTheory.n2w_11 :: run_rw;
val tiled_thread = prove(``cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) cs /\ binbuf env m bw /\ decode cw = SOME (w, h, cs) /\ env.bounds = [L; 255] /\
   env.sizes (EL 1 env.handles) = w * h /\ bins_ok ts tw bw L cw w h cs /\ th.tid = u /\ u < 4294967296 ==>
   SND (bexec tiled env th m) =
     if u < w * h then (G (EL 1 env.handles) u =+ pixel src cs (u MOD w) (u DIV w) (m (G (EL 1 env.handles) u))) m else m``,
  strip_tac >> drule decode_facts >> strip_tac >> `3 < LENGTH env.handles` by fs[binbuf_def] >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac) [`3`, `4`] >>
  `w * h <= 2048 * 2048` by (irule LESS_MONO_MULT2 >> simp[]) >>
  `w * h < 4294967296 /\ w < 4294967296 /\ h < 4294967296` by decide_tac >>
  asm_simp_tac kss (tiled_fold :: run_rw3) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_mul_n2w, lo_w] >>
  rewrite_tac [b2w_ne] >> Cases_on `u < w * h` >> asm_rewrite_tac [] >> TRY (simp_tac kss [] >> NO_TAC) >>
  `u MOD w < w /\ u DIV w < h` by (simp[arithmeticTheory.DIV_LT_X] >> fs[]) >>
  `u MOD w < 2048 /\ u DIV w < 2048` by decide_tac >>
  asm_simp_tac kss [urem_n2w, udiv_n2w, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >>
  `!th. resolve env (th:thread) (Buf 1) (w2n (n2w u : word32)) = SOME (G (EL 1 env.handles) u)` by fs[resolve_def] >>
  asm_simp_tac kss [] >>
  qabbrev_tac `px = u MOD w` >> qabbrev_tac `py = u DIV w` >>
  `0 < ts /\ ts < 4294967296 /\ tw < 4294967296 /\ 2 <= LENGTH bw /\ EL 0 bw = n2w ts /\ EL 1 bw = n2w tw /\
   LENGTH bw + L < 4294967296 /\ tile_ok ts tw cw bw L px py cs` by (fs[bins_ok_def] >> first_x_assum irule >> fs[Abbr `px`, Abbr `py`]) >>
  qpat_x_assum `tile_ok _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tile_ok_def]) >>
  qabbrev_tac `t = tidx ts tw px py` >>
  `!th j. j < LENGTH bw ==> resolve env (th:thread) (Buf 3) j = SOME (G (EL 3 env.handles) j)` by fs[resolve_def, binbuf_def] >>
  `!j. j < LENGTH bw ==> m (G (EL 3 env.handles) j) = EL j bw` by fs[binbuf_def] >>
  `udiv (n2w py) (n2w ts) * n2w tw + udiv (n2w px) (n2w ts) = (n2w t : word32)` by
     (`py < 4294967296 /\ px < 4294967296` by decide_tac >> simp[udiv_n2w, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w, Abbr `t`, tidx_def]) >>
  `w2n (n2w t + 4w : word32) = t + 4 /\ w2n (n2w t + 5w : word32) = t + 5` by simp[wordsTheory.word_add_n2w] >>
  `0 < LENGTH bw /\ 1 < LENGTH bw /\ t + 4 < LENGTH bw /\ t + 5 < LENGTH bw` by decide_tac >>
  asm_simp_tac kss [wordsTheory.word_add_n2w] >> CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
  `bound env 1 = 255` by simp[bound_def] >> `bound env 0 = L` by simp[bound_def] >> pop_assum SUBST1_TAC >>
  asm_rewrite_tac [] >>
  qmatch_goalsub_abbrev_tac `liter 22 _ L 0 (TH, m)` >>
  `L = (hi - lo) + (L - (hi - lo))` by decide_tac >> pop_assum (fn eq => once_rewrite_tac [eq]) >>
  rewrite_tac [liter_add, ADD_CLAUSES] >>
  qspecl_then [`hi - lo`, `0`, `TH`, `w2n (TH.regs 5)`, `m (G (EL 1 env.handles) u)`, `0`, `(REPLICATE 9 0, T)`] mp_tac tloop_steps >>
  `REPLICATE 9 (0:num) = [0; 0; 0; 0; 0; 0; 0; 0; 0]` by EVAL_TAC >>
  impl_tac >- (simp[Abbr `TH`, pixst_def, gst_def, fillst_def, combinTheory.APPLY_UPDATE_THM] >> fs[]) >> strip_tac >> asm_rewrite_tac [] >>
  qspecl_then [`L - (hi - lo)`, `hi - lo`, `TH with regs := r'`] mp_tac tloop_skips >>
  impl_tac >- (fs[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> decide_tac) >> strip_tac >> asm_rewrite_tac [] >>
  `TH.regs 19 = n2w u` by simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >>
  `r'' 3 = r' 3` by (qpat_x_assum `!r. r <> 22 ==> r'' r = _` (qspec_then `3` mp_tac) >> simp[]) >>
  `r' 3 = pixel src cs px py (m (G (EL 1 env.handles) u))` by
     (qpat_x_assum `pixst _ _ _ _ _ _` mp_tac >> simp[pixst_def] >> strip_tac >> fs[pixel_def] >> metis_tac[pixel_def]) >>
  `(TH with regs := r') with regs := r'' = TH with regs := r''` by simp[gpuMachineTheory.thread_component_equality] >>
  `!th. resolve env (th:thread) (Buf 1) u = SOME (G (EL 1 env.handles) u)` by fs[resolve_def] >>
  fs[]);

val tiled_bf = prove(``barrier_free tiled``, EVAL_TAC);
val tiled_runs = prove(``decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ hc < LENGTH bufs /\ hi < LENGTH bufs /\ hb < LENGTH bufs /\
   hc <> hi /\ hb <> hi /\ hs < LENGTH bufs /\ hs <> hi /\ LENGTH (EL hs bufs) < 4294967296 /\ srcs_ok (LENGTH (EL hs bufs)) cs /\ EL hc bufs = cw /\ EL hb bufs = bw /\ LENGTH (EL hi bufs) = w * h /\ N < 4294967296 /\ LENGTH bw < 4294967296 /\
   bins_ok ts tw bw L cw w h cs /\ env.handles = [hc; hi; hs; hb] /\ env.sizes = buf_size bufs /\ env.bounds = [L; 255] ==>
   runs env tiled_kernel N (\u (m : aloc -> word32).
     (!i. i < LENGTH cw ==> m (G hc i) = EL i cw) /\
     (!v. v < w * h ==> m (G hi v) = if v < u then pixel (EL hs bufs) cs (v MOD w) (v DIV w) (EL v (EL hi bufs)) else EL v (EL hi bufs)) /\
     (!a. (!v. a <> G hi v) ==> m a = buf_mem bufs a))``,
  rw[runs_def] >>
  qspecl_then [`tiled`, `init_thread tiled_kernel u`, `m`, `[]`] mp_tac bexec_steps >>
  `init_thread tiled_kernel u with cont := [Run tiled] = init_thread tiled_kernel u`
     by simp[init_thread_def, tiled_kernel_def, gpuMachineTheory.thread_component_equality] >>
  simp[tiled_bf] >> strip_tac >> first_assum (irule_at Any) >> simp[] >>
  `cmdbuf env m (EL hc bufs)` by fs[cmdbuf_def, buf_size_def, gpuMachineTheory.buf_mem_def] >>
  `binbuf env m (EL hb bufs)` by
     (fs[binbuf_def, buf_size_def] >> rpt strip_tac >>
      qpat_x_assum `!a. (!v. a <> G hi v) ==> _` (qspec_then `G hb i` mp_tac) >> simp[gpuMachineTheory.buf_mem_def]) >>
  `srcbuf env m (EL hs bufs)` by (fs[srcbuf_def, buf_size_def] >> rpt strip_tac >>
     qpat_x_assum `!a. (!v. a <> G hi v) ==> _` (qspec_then `G hs i` mp_tac) >> simp[gpuMachineTheory.buf_mem_def]) >>
  mp_tac (Q.INST [`cw` |-> `EL hc bufs`, `bw` |-> `EL hb bufs`, `th` |-> `init_thread tiled_kernel u`, `src` |-> `EL hs bufs`] tiled_thread) >>
  (impl_tac >- fs[init_thread_def, buf_size_def]) >> disch_then SUBST1_TAC >>
  `EL 1 env.handles = hi` by (asm_rewrite_tac [] >> EVAL_TAC) >>
  asm_rewrite_tac [] >> `h * w = w * h` by simp[] >> pop_assum SUBST_ALL_TAC >>
  Cases_on `u < w * h` >> asm_rewrite_tac [] >> rw[combinTheory.APPLY_UPDATE_THM] >>
  metis_tac[DECIDE ``!u v:num. ~(v < u) /\ v < u + 1 ==> v = u``, DECIDE ``!u v:num. v < u ==> v < u + 1``, DECIDE ``!u:num. u < u + 1``]);

val tiled_correct = prove(``decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ hc < LENGTH bufs /\ hi < LENGTH bufs /\ hb < LENGTH bufs /\
   hc <> hi /\ hb <> hi /\ hs < LENGTH bufs /\ hs <> hi /\ LENGTH (EL hs bufs) < 4294967296 /\ srcs_ok (LENGTH (EL hs bufs)) cs /\
   EL hc bufs = cw /\ EL hb bufs = bw /\ bins_ok ts tw bw L cw w h cs /\
   LENGTH (EL hi bufs) = w * h /\ 0 < gs /\ w * h <= ngroups * gs /\ ngroups * gs < 4294967296 ==>
   dispatch tiled_kernel bufs [hc; hi; hs; hb] [L; 255] ngroups gs = LUPDATE (draw (EL hs bufs) w h cs (EL hi bufs)) hi bufs``,
  (strip_tac >> qabbrev_tac `env = denv tiled_kernel bufs [hc; hi; hs; hb] [L; 255] ngroups gs` >>
  `LENGTH bw < 4294967296` by fs[bins_ok_def] >>
  qabbrev_tac `img = EL hi bufs` >>
  qabbrev_tac `Q = \u (m : aloc -> word32).
     (!i. i < LENGTH cw ==> m (G hc i) = EL i cw) /\
     (!v. v < w * h ==> m (G hi v) = if v < u then pixel (EL hs bufs) cs (v MOD w) (v DIV w) (EL v img) else EL v img) /\
     (!a. (!v. a <> G hi v) ==> m a = buf_mem bufs a)` >>
  qspecl_then [`tiled_kernel`, `bufs`, `[hc; hi; hs; hb]`, `[L; 255]`, `ngroups`, `gs`, `env`, `Q`]
    mp_tac (Q.GENL [`kern`, `bufs`, `handles`, `bounds`, `ngroups`, `gs`, `env`, `Q`] barrier_free_dispatch) >>
  impl_tac)
  >- (`env.handles = [hc; hi; hs; hb] /\ env.sizes = buf_size bufs /\ env.bounds = [L; 255]` by simp[Abbr `env`, denv_def] >>
  rpt conj_tac
  >- fs[markerTheory.Abbrev_def]
  >- simp[tiled_kernel_def, tiled_bf]
  >- simp[]
  >- (qunabbrev_tac `Q` >> qunabbrev_tac `img` >> MATCH_MP_TAC tiled_runs >> fs[] >> metis_tac[])
  >> simp[Abbr `Q`, gpuMachineTheory.buf_mem_def, Abbr `img`] >> rw[] >> Cases_on `a` >> fs[gpuMachineTheory.buf_mem_def]) >>
  (strip_tac >> asm_rewrite_tac [] >> qunabbrev_tac `Q` >> fs[] >>
  simp[gpuMachineTheory.write_back_def, listTheory.LIST_EQ_REWRITE, indexedListsTheory.EL_MAPi, listTheory.EL_LUPDATE] >>
  rpt strip_tac >> IF_CASES_TAC
  >- (rpt BasicProvers.VAR_EQ_TAC >> simp[draw_def, listTheory.LIST_EQ_REWRITE] >> rpt strip_tac >>
      `x' < w * h` by fs[] >> `x' < gs * ngroups` by fs[] >>
      qpat_x_assum `!v. v < w * h ==> m (G hi v) = _` (qspec_then `x'` mp_tac) >> simp[draw_def, listTheory.EL_GENLIST]) >>
  simp[listTheory.LIST_EQ_REWRITE] >> rpt strip_tac >>
  qpat_x_assum `!a. _ ==> m a = buf_mem bufs a` (qspec_then `G x x'` mp_tac) >> simp[gpuMachineTheory.buf_mem_def]) >>
  (rpt BasicProvers.VAR_EQ_TAC >> `x' < h * w` by (qpat_x_assum `x' < _` mp_tac >> fs[markerTheory.Abbrev_def]) >> `x' < gs * ngroups` by metis_tac[LESS_LESS_EQ_TRANS] >>
  qpat_x_assum `!v. v < h * w ==> _` (qspec_then `x'` mp_tac) >> simp[draw_def, listTheory.EL_GENLIST]));

Theorem covers_box = covers_box;
Theorem skip_untouched = skip;
Theorem pixel_filter = pixel_filter;
Theorem tiled_thread = tiled_thread;
Theorem tiled_correct = tiled_correct;
