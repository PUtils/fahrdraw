(* Shapes on the kernel: a triangle's samples at a pixel, found in words, are the specification's scovers, and so one cover command
   is the specification's step on the shape. A shape is a register, a bit a sample (smask). The two tests that skip a triangle are
   sound: a covered sample lies in the triangle's bounding box (covers_at_box), and an edge that has a sample inside has inside the
   corner of the samples where it is largest (best_corner), which is what the kernel tests. *)
Theory fdShape
Ancestors
  gpuMachine gpuSweep fdSpec fdKernel fdRun fdGrad list rich_list arithmetic integer integer_word
Libs
  wordsLib blastLib intLib fcpLib

val evc = TOP_DEPTH_CONV (fn t => if is_comb t andalso null (free_vars t) andalso
                                      (type_of t = ``:num`` orelse type_of t = ``:bool``) andalso
                                      not (numSyntax.is_numeral t) then CHANGED_CONV EVAL t else NO_CONV t);
val kss = std_ss ++ simpLib.rewrites (#rewrs (TypeBase.simpls_of ``:thread``));
val run_rw = [bexec_def, eval_def, binop_def, setreg_def, combinTheory.APPLY_UPDATE_THM, gpuMachineTheory.thread_component_equality,
              LET_THM, pairTheory.UNCURRY_DEF];
val run_rw3 = wordsTheory.n2w_11 :: run_rw;
val b2w_and = prove(``(b2w a && b2w b) = b2w (a /\ b)``, Cases_on `a` >> Cases_on `b` >> rewrite_tac[b2w_def] >> EVAL_TAC);

(* ---- A shape in a register ---- *)

val b2w_or = prove(``(b2w a || b2w b) = b2w (a \/ b)``, Cases_on `a` >> Cases_on `b` >> rewrite_tac[b2w_def] >> EVAL_TAC);
val b2w_i = prove(``b2w a = i2w (if a then 1 else 0) : word32``, Cases_on `a` >> rewrite_tac[b2w_def] >> EVAL_TAC);
val inside_w = prove(``ax < 32768 /\ ay < 32768 /\ bx < 32768 /\ by < 32768 /\ px < 32768 /\ py < 32768 ==>
  (b2w ((1w - (b2w ((n2w by - n2w ay : word32) < 0w) || (b2w ((n2w by - n2w ay : word32) = 0w) && b2w (0w < (n2w bx - n2w ax : word32))))) <=
        ((n2w bx - n2w ax) * (n2w py - n2w ay) - (n2w by - n2w ay) * (n2w px - n2w ax : word32))) : word32) =
  b2w (inside (&ax) (&ay) (&bx) (&by) (&px) (&py))``,
  strip_tac >> rewrite_tac [b2w_and, b2w_or] >>
  `(0w : word32) = i2w 0 /\ (1w : word32) = i2w 1` by EVAL_TAC >> asm_rewrite_tac [] >>
  rewrite_tac [GSYM integer_wordTheory.i2w_pos, i2w_sub, integer_wordTheory.word_i2w_mul] >>
  `ABS (&by - &ay : int) <= 32767 /\ ABS (&bx - &ax : int) <= 32767 /\ ABS (&py - &ay : int) <= 32767 /\ ABS (&px - &ax : int) <= 32767`
             by (rw[] >> intLib.ARITH_TAC) >>
  `ABS ((&bx - &ax) * (&py - &ay) : int) <= 1073676289 /\ ABS ((&by - &ay) * (&px - &ax) : int) <= 1073676289` by metis_tac[prod_bound] >>
  `ABS ((&bx - &ax) * (&py - &ay) - (&by - &ay) * (&px - &ax) : int) <= 2147352578` by intLib.ARITH_TAC >>
  `!i. ABS (i : int) <= 2147352578 ==> INT_MIN (:32) <= i /\ i <= INT_MAX (:32)` by metis_tac[in_range] >>
  qabbrev_tac `E = (&bx - &ax) * (&py - &ay) - (&by - &ay) * (&px - &ax) : int` >>
  qabbrev_tac `dy = &by - &ay : int` >> qabbrev_tac `dx = &bx - &ax : int` >>
  map_every (fn t => mp_tac (Q.INST [`i` |-> t] in_range) >> (impl_tac >- (fs[] >> intLib.ARITH_TAC)) >> strip_tac)
    [`dy`, `dx`, `E`, `0`, `1`] >>
  AP_TERM_TAC >>
  `(i2w dy < i2w 0 : word32 <=> dy < 0) /\ ((i2w dy : word32) = i2w 0 <=> dy = 0) /\ (i2w 0 < i2w dx : word32 <=> 0 < dx)` by metis_tac[wlt] >>
  asm_rewrite_tac [] >> rewrite_tac [b2w_i, i2w_sub] >>
  simp_tac std_ss [inside_def, top_left_def, GSYM edge_def] >>
  `edge (&ax) (&ay) (&bx) (&by) (&px) (&py) = E` by simp[edge_def, Abbr `E`] >>
  `&by - &ay = dy /\ &bx - &ax = dx` by simp[Abbr `dy`, Abbr `dx`] >> asm_rewrite_tac [] >>
  Cases_on `dy < 0 \/ dy = 0 /\ 0 < dx` >> asm_rewrite_tac [] >> simp_tac std_ss [] >>
  `(i2w (1 - 1) : word32) = i2w 0 /\ (i2w (1 - 0) : word32) = i2w 1` by (conj_tac >> AP_TERM_TAC >> intLib.ARITH_TAC) >> asm_rewrite_tac [] >>
  metis_tac[wlt, integerTheory.INT_LE_LT, intLib.ARITH_PROVE ``(1 <= x <=> 0 < x:int)``]);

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

val smask_def = Define `smask (sh : num -> bool) = (FCP i. i < 16 /\ sh i) : word32`;
val one_bit = prove(``!k. k < 32 ==> ((1w : word32) ' k <=> k = 0)``,
  rpt strip_tac >> qspecl_then [`k`, `0`] mp_tac bitTheory.BIT_TWO_POW >> simp[wordsTheory.word_index]);
val zero_bit = prove(``!k. k < 32 ==> ~((0w : word32) ' k)``, gen_tac >> mp_tac (Q.SPEC `k` (INST_TYPE [alpha |-> ``:32``] wordsTheory.word_0)) >> simp[]);
val mask_ix = prove(``!k sh. k < 32 ==> (smask sh ' k <=> k < 16 /\ sh k)``, srw_tac [fcpLib.FCP_ss] [smask_def]);
val mask_or = prove(``(smask a || smask b) = smask (\i. a i \/ b i)``,
  srw_tac [fcpLib.FCP_ss] [smask_def, wordsTheory.word_or_def] >> metis_tac[]);
val mask_xor = prove(``(smask a ?? smask b) = smask (\i. a i <> b i)``,
  srw_tac [fcpLib.FCP_ss] [smask_def, wordsTheory.word_xor_def] >> metis_tac[]);
val mask_none = prove(``smask (\i. F) = 0w``, srw_tac [fcpLib.FCP_ss] [smask_def, wordsTheory.word_0]);
val mask_step = prove(``i < 16 ==> (smask (\j. j < i /\ s j) || (b2w (s i) << i)) = smask (\j. j < SUC i /\ s j)``,
  strip_tac >> Cases_on `s i` >> srw_tac [fcpLib.FCP_ss] [wordsTheory.word_or_def, wordsTheory.word_lsl_def, b2w_def, mask_ix, one_bit, zero_bit] >>
  rename1 `x < 32` >> `x < SUC i <=> x < i \/ x = i` by decide_tac >>
  Cases_on `x = i` >> fs[one_bit, zero_bit] >> Cases_on `i <= x` >> fs[one_bit, zero_bit]);
val mask_bit = prove(``i < 16 ==> ((smask sh >>> i) && 1w) = if sh i then 1w else 0w``,
  strip_tac >> Cases_on `sh i` >> srw_tac [fcpLib.FCP_ss] [wordsTheory.word_and_def, wordsTheory.word_lsr_def, one_bit, zero_bit] >>
  rename1 `k < 32` >> Cases_on `k = 0` >> fs[mask_ix]);
val count_pos = prove(``0 < scount sh <=> ?i. i < 16 /\ sh i``,
  rewrite_tac[scount_def] >> eq_tac >> strip_tac >| [
    CCONTR_TAC >> `GENLIST (\i. if sh i then 1n else 0) 16 = GENLIST (\i. 0) 16` by (irule listTheory.GENLIST_CONG >> rw[] >> metis_tac[]) >>
    fs[] >> qpat_x_assum `0 < _` mp_tac >> EVAL_TAC,
    CCONTR_TAC >> fs[listTheory.SUM_eq_0, listTheory.MEM_GENLIST] >> first_x_assum (qspec_then `1` mp_tac) >> simp[] >> qexists_tac `i` >> asm_simp_tac std_ss []]);
val mask_ne = prove(``(smask sh <> 0w) <=> 0 < scount sh``,
  rewrite_tac[count_pos] >> srw_tac [fcpLib.FCP_ss] [smask_def, wordsTheory.word_0] >> eq_tac >> strip_tac >| [metis_tac[], qexists_tac `i` >> simp[]]);
val sum_le = prove(``!n f. (!i. f i <= 1n) ==> SUM (GENLIST f n) <= n``,
  Induct >> rpt strip_tac >> simp[listTheory.GENLIST, listTheory.SUM_SNOC] >> res_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> decide_tac);
val count_le = prove(``scount sh <= 16``, rewrite_tac[scount_def] >> irule sum_le >> rw[]);

(* ---- The edges at the samples ---- *)

(* Edge k's registers: from (ax, ay) to (bx, by), its value at the pixel's corner (X, Y), its differences and its bias. *)
val edgest_def = Define `
  edgest th k ax ay bx by X Y <=>
    ax < 32768n /\ ay < 32768n /\ bx < 32768n /\ by < 32768n /\ X + 15 < 32768n /\ Y + 15 < 32768n /\
    th.regs (92 + k) = n2w bx - n2w ax /\ th.regs (95 + k) = n2w by - n2w ay /\
    th.regs (98 + k) = 1w - (b2w ((n2w by - n2w ay : word32) < 0w) || (b2w ((n2w by - n2w ay : word32) = 0w) && b2w (0w < (n2w bx - n2w ax : word32)))) /\
    th.regs (89 + k) = (n2w bx - n2w ax) * (n2w Y - n2w ay) - (n2w by - n2w ay) * (n2w X - n2w ax)`;
val shift_w = prove(``(f * (n2w Y - ay) - g * (n2w X - ax) + f * n2w oy - g * n2w ox : word32) = f * (n2w (Y + oy) - ay) - g * (n2w (X + ox) - ax)``,
  rewrite_tac[GSYM wordsTheory.word_add_n2w, wordsTheory.word_sub_def, wordsTheory.WORD_LEFT_ADD_DISTRIB, wordsTheory.WORD_NEG_ADD] >>
  simp_tac std_ss [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]);
val edge_at = prove(``edgest th k ax ay bx by X Y /\ ox < 16 /\ oy < 16 ==>
   (b2w (th.regs (98 + k) <= th.regs (89 + k) + th.regs (92 + k) * n2w oy - th.regs (95 + k) * n2w ox) =
    b2w (inside (&ax) (&ay) (&bx) (&by) (&(X + ox)) (&(Y + oy))))``,
  rewrite_tac[edgest_def] >> strip_tac >> asm_rewrite_tac[shift_w] >>
  mp_tac (Q.INST [`px` |-> `X + ox`, `py` |-> `Y + oy`] inside_w) >> (impl_tac >- decide_tac) >> strip_tac >> asm_rewrite_tac[]);
(* The corner of the pixel's samples where an edge is largest: the kernel tests the edge there, and skips the triangle if it is
   outside, as every sample then is. *)
val wltb = prove(``ABS (x:int) <= 2147352578 /\ ABS y <= 2147352578 ==> ((i2w x : word32) < i2w y <=> x < y)``,
  strip_tac >> mp_tac (Q.INST [`i` |-> `x`] (SPEC_ALL in_range)) >> mp_tac (Q.INST [`i` |-> `y`] (SPEC_ALL in_range)) >> asm_rewrite_tac[] >>
  rpt strip_tac >> mp_tac (Q.INST [`a` |-> `x`, `b` |-> `y`] (SPEC_ALL wlt)) >> asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]);
val sgn = prove(``a < 32768 /\ b < 32768 ==> ((n2w b - n2w a : word32) < 0w <=> b < a) /\ (0w < (n2w b - n2w a : word32) <=> a < b)``,
  strip_tac >> `(0w : word32) = i2w 0` by EVAL_TAC >> pop_assum (fn th => rewrite_tac[th]) >>
  rewrite_tac [GSYM integer_wordTheory.i2w_pos, i2w_sub] >>
  `ABS (&b - &a : int) <= 2147352578 /\ ABS (0 : int) <= 2147352578` by (rw[] >> intLib.ARITH_TAC) >>
  asm_simp_tac std_ss [wltb] >> intLib.ARITH_TAC);
val b2w_mul = prove(``b2w p * x = if p then x else 0w``, rw[b2w_def]);
val best_at = prove(``edgest th k ax ay bx by X Y ==>
   (b2w (th.regs (98 + k) <= th.regs (89 + k) + b2w (0w < th.regs (92 + k)) * (th.regs (92 + k) * 15w) +
                             b2w (th.regs (95 + k) < 0w) * ((0w - th.regs (95 + k)) * 15w)) =
    b2w (inside (&ax) (&ay) (&bx) (&by) (&(X + if by < ay then 15 else 0)) (&(Y + if ax < bx then 15 else 0))))``,
  strip_tac >>
  mp_tac (Q.INST [`ox` |-> `if by < ay then 15 else 0`, `oy` |-> `if ax < bx then 15 else 0`] edge_at) >> (impl_tac >- rw[]) >>
  disch_then (assume_tac o GSYM) >> asm_rewrite_tac[] >> AP_TERM_TAC >> AP_TERM_TAC >>
  `th.regs (92 + k) = n2w bx - n2w ax /\ th.regs (95 + k) = n2w by - n2w ay /\ ax < 32768 /\ ay < 32768 /\ bx < 32768 /\ by < 32768`
     by fs[edgest_def] >>
  `(0w < th.regs (92 + k) <=> ax < bx) /\ (th.regs (95 + k) < 0w <=> by < ay)` by (asm_rewrite_tac[] >> metis_tac[sgn]) >>
  rewrite_tac[b2w_mul] >> asm_rewrite_tac[] >> Cases_on `ax < bx` >> Cases_on `by < ay` >> asm_rewrite_tac[] >>
  rewrite_tac[wordsTheory.WORD_MULT_CLAUSES, wordsTheory.WORD_ADD_0, wordsTheory.word_sub_def, wordsTheory.WORD_NEG_LMUL, wordsTheory.WORD_NEG_0]);
val inside_mono = prove(``edge ax ay bx by px py <= edge ax ay bx by qx qy /\ inside ax ay bx by px py ==> inside ax ay bx by qx qy``,
  rewrite_tac[inside_def] >> Q.SPEC_TAC (`edge ax ay bx by px py`, `E1`) >> Q.SPEC_TAC (`edge ax ay bx by qx qy`, `E2`) >>
  Cases_on `top_left ax ay bx by` >> asm_rewrite_tac[] >> intLib.ARITH_TAC);
val best1 = prove(``oy < 16 ==> 0 <= (&b - &a) * (&(if a < b then 15 else 0) - &oy) : int``,
  strip_tac >> Cases_on `a < b` >> asm_rewrite_tac[] >| [
    irule LE_MUL >> intLib.ARITH_TAC,
    `(&b - &a) * (&0 - &oy) = (&a - &b) * &oy : int` by INT_RING_TAC >> pop_assum SUBST1_TAC >> irule LE_MUL >> intLib.ARITH_TAC]);
val le_diff = prove(``0 <= P /\ 0 <= Q /\ B - A = P + Q ==> (A:int) <= B``, intLib.ARITH_TAC);
val best_corner = prove(``inside (&ax) (&ay) (&bx) (&by) (&(X + ox)) (&(Y + oy)) /\ ox < 16 /\ oy < 16 ==>
   inside (&ax) (&ay) (&bx) (&by) (&(X + if by < ay then 15 else 0)) (&(Y + if ax < bx then 15 else 0))``,
  strip_tac >> match_mp_tac (GEN_ALL inside_mono) >> qexists_tac `&(Y + oy)` >> qexists_tac `&(X + ox)` >> asm_rewrite_tac[] >>
  match_mp_tac (GEN_ALL le_diff) >> qexists_tac `(&ay - &by) * (&(if by < ay then 15 else 0) - &ox)` >>
  qexists_tac `(&bx - &ax) * (&(if ax < bx then 15 else 0) - &oy)` >>
  (conj_tac >- (match_mp_tac (GEN_ALL best1) >> first_assum ACCEPT_TAC)) >> (conj_tac >- (match_mp_tac (GEN_ALL best1) >> first_assum ACCEPT_TAC)) >>
  rewrite_tac[edge_def, GSYM INT_ADD] >> INT_RING_TAC);

(* ---- The samples ---- *)

val el_samples = prove(``i < 16 ==> FST (EL i samples) < 16 /\ SND (EL i samples) < 16``,
  strip_tac >> `EVERY (\p. FST p < 16 /\ SND p < 16) samples /\ LENGTH samples = 16` by EVAL_TAC >> fs[listTheory.EVERY_EL]);
(* Sample i of the pixel at (X, Y) inside the three edges of a triangle wound positively. *)
val insamp_def = Define `
  insamp x0 y0 x1 y1 x2 y2 X Y i <=>
    inside (&x0) (&y0) (&x1) (&y1) (&(X + FST (EL i samples))) (&(Y + SND (EL i samples))) /\
    inside (&x1) (&y1) (&x2) (&y2) (&(X + FST (EL i samples))) (&(Y + SND (EL i samples))) /\
    inside (&x2) (&y2) (&x0) (&y0) (&(X + FST (EL i samples))) (&(Y + SND (EL i samples)))`;
val smp_def = Define `
  smp i x y = Set 88 (Bin IOr (Reg 88) (Bin IShl
     (Bin IAnd (Bin IAnd (Bin SLe (Reg 98) (Bin ISub (Bin IAdd (Reg 89) (Bin IMul (Reg 92) (Const (n2w y)))) (Bin IMul (Reg 95) (Const (n2w x)))))
                         (Bin SLe (Reg 99) (Bin ISub (Bin IAdd (Reg 90) (Bin IMul (Reg 93) (Const (n2w y)))) (Bin IMul (Reg 96) (Const (n2w x))))))
               (Bin SLe (Reg 100) (Bin ISub (Bin IAdd (Reg 91) (Bin IMul (Reg 94) (Const (n2w y)))) (Bin IMul (Reg 97) (Const (n2w x))))))
     (Const (n2w i))))`;
val edgest_88 = prove(``edgest (th with regs := (88 =+ v) r) 0 ax ay bx by X Y = edgest (th with regs := r) 0 ax ay bx by X Y /\
   edgest (th with regs := (88 =+ v) r) 1 ax ay bx by X Y = edgest (th with regs := r) 1 ax ay bx by X Y /\
   edgest (th with regs := (88 =+ v) r) 2 ax ay bx by X Y = edgest (th with regs := r) 2 ax ay bx by X Y``,
  simp[edgest_def, combinTheory.APPLY_UPDATE_THM]);
val shift_i = prove(``i < 16 ==> w2n ((n2w i : word32) && 31w) = i``,
  strip_tac >> `(31w : word32) = n2w (2 ** 5 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[wordsTheory.WORD_AND_EXP_SUB1] >> simp[]);
val smp_run = prove(``i < 16 /\ EL i samples = (x, y) /\ edgest th 0 x0 y0 x1 y1 X Y /\ edgest th 1 x1 y1 x2 y2 X Y /\ edgest th 2 x2 y2 x0 y0 X Y /\
    th.regs 88 = smask (\j. j < i /\ insamp x0 y0 x1 y1 x2 y2 X Y j) ==>
    bexec (smp i x y) env th m = (th with regs := (88 =+ smask (\j. j < SUC i /\ insamp x0 y0 x1 y1 x2 y2 X Y j)) th.regs, m)``,
  strip_tac >> `x < 16 /\ y < 16` by (mp_tac el_samples >> asm_rewrite_tac[]) >>
  map_every (fn q => mp_tac (Q.INST q edge_at) >> (impl_tac >- simp[]) >> simp_tac std_ss [] >> strip_tac)
    [[`k` |-> `0`, `ax` |-> `x0`, `ay` |-> `y0`, `bx` |-> `x1`, `by` |-> `y1`, `ox` |-> `x`, `oy` |-> `y`],
     [`k` |-> `1`, `ax` |-> `x1`, `ay` |-> `y1`, `bx` |-> `x2`, `by` |-> `y2`, `ox` |-> `x`, `oy` |-> `y`],
     [`k` |-> `2`, `ax` |-> `x2`, `ay` |-> `y2`, `bx` |-> `x0`, `by` |-> `y0`, `ox` |-> `x`, `oy` |-> `y`]] >>
  asm_simp_tac kss [smp_def, bexec_def, eval_def, binop_def, setreg_def, shift_i] >> rewrite_tac[b2w_and] >>
  `(inside (&x0) (&y0) (&x1) (&y1) (&(X + x)) (&(Y + y)) /\ inside (&x1) (&y1) (&x2) (&y2) (&(X + x)) (&(Y + y))) /\
   inside (&x2) (&y2) (&x0) (&y0) (&(X + x)) (&(Y + y)) <=> insamp x0 y0 x1 y1 x2 y2 X Y i` by (asm_simp_tac std_ss [insamp_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >> mp_tac (Q.INST [`s` |-> `insamp x0 y0 x1 y1 x2 y2 X Y`] mask_step) >> asm_rewrite_tac[] >> disch_then SUBST1_TAC >> REFL_TAC);
val SMP = [(9, 9), (7, 5), (5, 10), (12, 7), (3, 6), (10, 13), (13, 11), (11, 3), (6, 14), (8, 1), (4, 2), (2, 12), (0, 8), (15, 4), (14, 15), (1, 0)];
val samples_smp = prove(list_mk_comb(``$= : stmt -> stmt -> bool``, [``rk_samples``, ``Seq (Set 88 (Const 0w)) ^(
    let val ts = List.tabulate (16, fn i => let val (x, y) = List.nth (SMP, i) in
                   list_mk_comb(``smp``, map (numSyntax.term_of_int) [i, x, y]) end)
    in List.foldr (fn (a, b) => ``Seq ^a ^b``) (last ts) (List.take (ts, 15)) end)``]),
  rewrite_tac[rk_samples_def, smp_def]);
val mask_start = prove(``0w = smask (\j. j < 0 /\ s j)``, simp[mask_none]);
val seq_c = prove(``bexec s1 env th m = (th1, m) ==> !s2. bexec (Seq s1 s2) env th m = bexec s2 env th1 m``,
  strip_tac >> asm_simp_tac std_ss [bexec_def, LET_THM]);
val smp_step = prove(``edgest th 0 x0 y0 x1 y1 X Y /\ edgest th 1 x1 y1 x2 y2 X Y /\ edgest th 2 x2 y2 x0 y0 X Y /\ i < 16 /\ EL i samples = (x, y) ==>
    bexec (smp i x y) env (th with regs := (88 =+ smask (\j. j < i /\ insamp x0 y0 x1 y1 x2 y2 X Y j)) th.regs) m =
    (th with regs := (88 =+ smask (\j. j < SUC i /\ insamp x0 y0 x1 y1 x2 y2 X Y j)) th.regs, m)``,
  strip_tac >> `th with regs := th.regs = th` by simp[gpuMachineTheory.thread_component_equality] >>
  mp_tac (Q.INST [`th` |-> `th with regs := (88 =+ smask (\j. j < i /\ insamp x0 y0 x1 y1 x2 y2 X Y j)) th.regs`] smp_run) >>
  (impl_tac >- (asm_rewrite_tac[edgest_88] >> simp_tac kss [combinTheory.APPLY_UPDATE_THM])) >>
  disch_then SUBST1_TAC >> simp_tac kss [combinTheory.UPDATE_EQ]);
val steps = List.tabulate (16, fn i =>
  let val (x, y) = List.nth (SMP, i); val n = numSyntax.term_of_int; val k = n i
  in REWRITE_RULE [EVAL ``SUC ^k``, EVAL ``EL ^k samples``, EVAL ``^k < 16``] (INST [``i:num`` |-> k, ``x:num`` |-> n x, ``y:num`` |-> n y] smp_step) end);
val samples_run = prove(``edgest th 0 x0 y0 x1 y1 X Y /\ edgest th 1 x1 y1 x2 y2 X Y /\ edgest th 2 x2 y2 x0 y0 X Y ==>
    ?r'. bexec rk_samples env th m = (th with regs := r', m) /\ r' 88 = smask (insamp x0 y0 x1 y1 x2 y2 X Y) /\
         !r. r <> 88 ==> r' r = th.regs r``,
  strip_tac >> rewrite_tac[samples_smp] >>
  `bexec (Set 88 (Const 0w)) env th m = (th with regs := (88 =+ smask (\j. j < 0 /\ insamp x0 y0 x1 y1 x2 y2 X Y j)) th.regs, m)`
     by simp_tac kss [bexec_def, eval_def, setreg_def, GSYM mask_start] >>
  pop_assum (fn h => rewrite_tac[MATCH_MP seq_c h]) >>
  map_every (fn h => mp_tac h >> (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
                     disch_then (fn e => rewrite_tac[MATCH_MP seq_c e, e])) steps >>
  `smask (\j. j < 16 /\ insamp x0 y0 x1 y1 x2 y2 X Y j) = smask (insamp x0 y0 x1 y1 x2 y2 X Y)`
     by (srw_tac [fcpLib.FCP_ss] [smask_def] >> metis_tac[]) >>
  qexists_tac `(88 =+ smask (insamp x0 y0 x1 y1 x2 y2 X Y)) th.regs` >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]);

val area_w = prove(``x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 ==>
   ((n2w x1 - n2w x0) * (n2w y2 - n2w y0) - (n2w y1 - n2w y0) * (n2w x2 - n2w x0) : word32) =
     i2w (edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)) /\
   INT_MIN (:32) <= edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) /\ edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) <= INT_MAX (:32)``,
  strip_tac >> rewrite_tac [GSYM integer_wordTheory.i2w_pos, i2w_sub, integer_wordTheory.word_i2w_mul, edge_def] >>
  irule in_range >>
  `ABS (&x1 - &x0 : int) <= 32767 /\ ABS (&y2 - &y0 : int) <= 32767 /\ ABS (&y1 - &y0 : int) <= 32767 /\ ABS (&x2 - &x0 : int) <= 32767`
     by (rw[] >> intLib.ARITH_TAC) >>
  `ABS ((&x1 - &x0) * (&y2 - &y0) : int) <= 1073676289 /\ ABS ((&y1 - &y0) * (&x2 - &x0) : int) <= 1073676289` by metis_tac[prod_bound] >>
  intLib.ARITH_TAC);

(* ---- A triangle ---- *)

val smask_cong = prove(``(!i. i < 16 ==> (a i <=> b i)) ==> smask a = smask b``,
  strip_tac >> srw_tac [fcpLib.FCP_ss] [smask_def] >> metis_tac[]);
(* A point a triangle covers lies in its bounding box. *)
val covers_at_box = prove(``covers_at (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) (&cx) (&cy) ==>
   (x0 <= cx \/ x1 <= cx \/ x2 <= cx) /\ (cx <= x0 \/ cx <= x1 \/ cx <= x2) /\
   (y0 <= cy \/ y1 <= cy \/ y2 <= cy) /\ (cy <= y0 \/ cy <= y1 \/ cy <= y2)``,
  strip_tac >> fs[covers_at_def, LET_THM] >> Cases_on `0 < edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)` >> fs[]
  >- (drule_all box_pos >> simp[INT_OF_NUM_LE])
  >> `0 < edge (&x0) (&y0) (&x2) (&y2) (&x1) (&y1)` by
       (`edge (&x0) (&y0) (&x2) (&y2) (&x1) (&y1) = -edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)` by (rewrite_tac[edge_def] >> INT_RING_TAC) >>
        pop_assum SUBST1_TAC >> metis_tac[intLib.ARITH_PROVE ``!a:int. a <> 0 /\ ~(0 < a) ==> 0 < -a``]) >>
  drule_all box_pos >> simp[INT_OF_NUM_LE] >> metis_tac[]);
val back8 = prove(``(n2w (X + 8) - 8w : word32) = n2w X``, rewrite_tac[GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_SUB]);
val corner_run = prove(``th.regs 6 = n2w x0 /\ th.regs 7 = n2w y0 /\ th.regs 8 = n2w x1 /\ th.regs 9 = n2w y1 /\ th.regs 13 = n2w x2 /\ th.regs 12 = n2w y2 /\
    th.regs 17 = n2w (X + 8) /\ th.regs 16 = n2w (Y + 8) /\ X + 15 < 32768 /\ Y + 15 < 32768 /\
    x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 ==>
    ?r'. bexec rk_corner env th m = (th with regs := r', m) /\ edgest (th with regs := r') 0 x0 y0 x1 y1 X Y /\
         edgest (th with regs := r') 1 x1 y1 x2 y2 X Y /\ edgest (th with regs := r') 2 x2 y2 x0 y0 X Y /\
         !r. ~(89 <= r /\ r <= 100) ==> r' r = th.regs r``,
  strip_tac >> asm_simp_tac kss (rk_corner_def :: back8 :: run_rw) >> CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, back8] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >>
  asm_simp_tac kss [edgest_def, Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >>
  rpt (IF_CASES_TAC >- fs[]) >> rewrite_tac[]);
val add_run = prove(``th.regs 86 = smask sh /\ th.regs 87 = n2w rule /\ rule <= 1 /\ th.regs 88 = smask s ==>
    bexec rk_add env th m = (th with regs := (86 =+ smask (\i. if rule = 0 then sh i \/ s i else sh i <> s i)) th.regs, m)``,
  strip_tac >> `rule = 0 \/ rule = 1` by decide_tac >> BasicProvers.VAR_EQ_TAC >>
  asm_simp_tac kss (rk_add_def :: b2w_ne :: mask_or :: mask_xor :: run_rw3) >> CONV_TAC evc >> simp[mask_or, mask_xor]);
val sampled_run = prove(``edgest th 0 x0 y0 x1 y1 X Y /\ edgest th 1 x1 y1 x2 y2 X Y /\ edgest th 2 x2 y2 x0 y0 X Y /\
    th.regs 86 = smask sh /\ th.regs 87 = n2w rule /\ rule <= 1 ==>
    ?r'. bexec rk_sampled env th m = (th with regs := r', m) /\
         r' 86 = smask (\i. if rule = 0 then sh i \/ insamp x0 y0 x1 y1 x2 y2 X Y i else sh i <> insamp x0 y0 x1 y1 x2 y2 X Y i) /\
         !r. r <> 86 /\ r <> 88 ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn q => mp_tac (Q.INST q best_at) >> asm_rewrite_tac[] >> simp_tac std_ss [] >> strip_tac)
    [[`k` |-> `0`, `ax` |-> `x0`, `ay` |-> `y0`, `bx` |-> `x1`, `by` |-> `y1`], [`k` |-> `1`, `ax` |-> `x1`, `ay` |-> `y1`, `bx` |-> `x2`, `by` |-> `y2`],
     [`k` |-> `2`, `ax` |-> `x2`, `ay` |-> `y2`, `bx` |-> `x0`, `by` |-> `y0`]] >>
  rewrite_tac[rk_sampled_def] >> once_rewrite_tac[bexec_def] >> asm_simp_tac kss [eval_def, binop_def] >> rewrite_tac[b2w_and, b2w_ne] >>
  qmatch_goalsub_abbrev_tac `if B then _ else _` >> Cases_on `B` >> asm_rewrite_tac[] >| [
    mp_tac samples_run >> asm_rewrite_tac[] >> strip_tac >> simp_tac kss [bexec_def, LET_THM, pairTheory.UNCURRY_DEF] >> asm_simp_tac kss [pairTheory.UNCURRY_DEF] >>
    mp_tac (Q.INST [`th` |-> `th with regs := r'`, `s` |-> `insamp x0 y0 x1 y1 x2 y2 X Y`] add_run) >> (impl_tac >- simp[]) >> disch_then SUBST1_TAC >>
    simp_tac kss [] >> qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >> simp[Abbr `RR`, combinTheory.APPLY_UPDATE_THM],
    simp_tac kss [bexec_def] >> qexists_tac `th.regs` >> `th with regs := th.regs = th` by simp[gpuMachineTheory.thread_component_equality] >>
    asm_rewrite_tac[] >> irule smask_cong >> rpt strip_tac >>
    `~insamp x0 y0 x1 y1 x2 y2 X Y i` suffices_by (rw[]) >>
    strip_tac >> fs[insamp_def] >> `FST (EL i samples) < 16 /\ SND (EL i samples) < 16` by metis_tac[el_samples] >>
    metis_tac[best_corner, markerTheory.Abbrev_def]]);
val ls_n = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <=+ n2w b <=> a <= b)``, simp[wordsTheory.word_ls_n2w]);
val fwd7 = prove(``(n2w (X + 8) + 7w : word32) = n2w (X + 15)``, rewrite_tac[wordsTheory.word_add_n2w] >> AP_TERM_TAC >> decide_tac);
val none_run = prove(``th.regs 86 = smask sh /\ (!i. i < 16 ==> ~s i) ==>
   ?r'. th = th with regs := r' /\ r' 86 = smask (\i. if rule = 0n then sh i \/ s i else sh i <> s i) /\
        !r. ~(r = 8 \/ r = 9 \/ 12 <= r /\ r <= 15 \/ 86 <= r /\ r <= 100) ==> r' r = th.regs r``,
  strip_tac >> qexists_tac `th.regs` >> simp[gpuMachineTheory.thread_component_equality] >> irule smask_cong >> rw[]);
val wound_run = prove(``th.regs 6 = n2w x0 /\ th.regs 7 = n2w y0 /\ th.regs 8 = n2w x1 /\ th.regs 9 = n2w y1 /\ th.regs 13 = n2w x2 /\ th.regs 12 = n2w y2 /\
    th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ px < 2048 /\ py < 2048 /\
    x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 /\
    th.regs 86 = smask sh /\ th.regs 87 = n2w rule /\ rule <= 1 ==>
    ?r'. bexec rk_wound env th m = (th with regs := r', m) /\
         r' 86 = smask (\i. if rule = 0 then sh i \/ scovers x0 y0 x1 y1 x2 y2 px py i else sh i <> scovers x0 y0 x1 y1 x2 y2 px py i) /\
         !r. ~(r = 8 \/ r = 9 \/ 12 <= r /\ r <= 15 \/ 86 <= r /\ r <= 100) ==> r' r = th.regs r``,
  strip_tac >> `16 * px + 15 < 32768 /\ 16 * py + 15 < 32768 /\ 16 * px < 4294967296 /\ 16 * py < 4294967296 /\
                16 * px + 15 < 4294967296 /\ 16 * py + 15 < 4294967296` by decide_tac >>
  rewrite_tac[rk_wound_def] >> once_rewrite_tac[bexec_def] >> asm_simp_tac kss [eval_def, binop_def, back8, fwd7] >>
  asm_simp_tac std_ss [ls_n, DECIDE ``a < 32768 ==> a < 4294967296n``] >> rewrite_tac[b2w_and, b2w_or, b2w_ne] >>
  qmatch_goalsub_abbrev_tac `if B then _ else _` >> reverse (Cases_on `B`) >> asm_rewrite_tac[]
  >- (simp_tac kss [bexec_def] >> qexists_tac `th.regs` >> `th with regs := th.regs = th` by simp[gpuMachineTheory.thread_component_equality] >>
      asm_rewrite_tac[] >> irule smask_cong >> rpt strip_tac >> `~scovers x0 y0 x1 y1 x2 y2 px py i` suffices_by rw[] >> strip_tac >> fs[scovers_def] >>
      `FST (EL i samples) < 16 /\ SND (EL i samples) < 16` by metis_tac[el_samples] >> drule covers_at_box >>
      disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
      `16 * px <= 16 * px + FST (EL i samples) /\ 16 * px + FST (EL i samples) <= 16 * px + 15 /\
       16 * py <= 16 * py + SND (EL i samples) /\ 16 * py + SND (EL i samples) <= 16 * py + 15` by decide_tac >>
      metis_tac[LESS_EQ_TRANS]) >>
  asm_simp_tac kss (wordsTheory.word_add_n2w :: run_rw3) >> mp_tac area_w >> (impl_tac >- asm_rewrite_tac []) >> strip_tac >> asm_rewrite_tac [] >>
  qabbrev_tac `E = edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)` >>
  mp_tac (Q.INST [`i` |-> `0`] (SPEC_ALL in_range)) >> (impl_tac >- intLib.ARITH_TAC) >> strip_tac >>
  `(i2w E <> (0w : word32) <=> E <> 0) /\ (i2w E < (0w : word32) <=> E < 0)`
    by (`(0w : word32) = i2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >> metis_tac[wlt]) >>
  asm_rewrite_tac [b2w_ne] >>
  Cases_on `E = 0`
  >- (asm_rewrite_tac[] >> qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
      simp[Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >> irule smask_cong >> rpt strip_tac >>
      `~scovers x0 y0 x1 y1 x2 y2 px py i` by fs[scovers_def, covers_at_def, LET_THM] >> rw[]) >>
  asm_rewrite_tac[] >> Cases_on `E < 0` >> asm_rewrite_tac[] >> CONV_TAC evc >> simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >> qmatch_goalsub_abbrev_tac `bexec rk_corner env TH m` >| [
    mp_tac (Q.INST [`th` |-> `TH`, `x1` |-> `x2`, `y1` |-> `y2`, `x2` |-> `x1`, `y2` |-> `y1`, `X` |-> `16 * px`, `Y` |-> `16 * py`] corner_run),
    mp_tac (Q.INST [`th` |-> `TH`, `X` |-> `16 * px`, `Y` |-> `16 * py`] corner_run)] >>
  (impl_tac >- simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >> asm_simp_tac kss [pairTheory.UNCURRY_DEF] >> ALL_TAC >>
  qmatch_goalsub_abbrev_tac `bexec rk_sampled env TH2 m` >| [
    mp_tac (Q.INST [`th` |-> `TH2`, `x1` |-> `x2`, `y1` |-> `y2`, `x2` |-> `x1`, `y2` |-> `y1`, `X` |-> `16 * px`, `Y` |-> `16 * py`] sampled_run),
    mp_tac (Q.INST [`th` |-> `TH2`, `X` |-> `16 * px`, `Y` |-> `16 * py`] sampled_run)] >>
  (impl_tac >- (simp[Abbr `TH2`] >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM])) >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `r''` >> (conj_tac >- simp[Abbr `TH`, Abbr `TH2`, gpuMachineTheory.thread_component_equality]) >>
  (conj_tac >- (asm_rewrite_tac[] >> irule smask_cong >> rpt strip_tac >> simp[] >>
     simp[scovers_def, insamp_def, covers_at_def, LET_THM] >>
     `~(0 < E) \/ 0 < E` by metis_tac[] >> TRY (`0 < E` by intLib.ARITH_TAC) >> TRY (`~(0 < E)` by intLib.ARITH_TAC) >> asm_rewrite_tac[] >> simp[])) >>
  rpt strip_tac >> qpat_x_assum `!r. r <> 86 /\ _ ==> _` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >> disch_then SUBST1_TAC >>
  simp[Abbr `TH2`] >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[]);

(* ---- The share of the samples ---- *)

val genl = EVAL ``GENLIST (\i. if sh i then 1n else 0) 16``;
val bits_sum = prove(``(((((((((((((((smask sh && 1w) + ((smask sh >>> 1) && 1w)) + ((smask sh >>> 2) && 1w)) + ((smask sh >>> 3) && 1w)) + ((smask sh >>> 4) && 1w)) +
     ((smask sh >>> 5) && 1w)) + ((smask sh >>> 6) && 1w)) + ((smask sh >>> 7) && 1w)) + ((smask sh >>> 8) && 1w)) + ((smask sh >>> 9) && 1w)) +
     ((smask sh >>> 10) && 1w)) + ((smask sh >>> 11) && 1w)) + ((smask sh >>> 12) && 1w)) + ((smask sh >>> 13) && 1w)) + ((smask sh >>> 14) && 1w)) +
     ((smask sh >>> 15) && 1w) = (n2w (scount sh) : word32)``,
  `(smask sh && 1w) = if sh 0 then 1w else 0w` by (mp_tac (Q.INST [`i` |-> `0`] mask_bit) >> simp[]) >>
  asm_simp_tac std_ss [mask_bit] >> rewrite_tac[scount_def] >> rewrite_tac[genl] >>
  `!p. (if p then 1w else 0w : word32) = n2w (if p then 1 else 0)` by rw[] >> asm_rewrite_tac[wordsTheory.word_add_n2w] >>
  AP_TERM_TAC >> simp[listTheory.SUM]);

(* ---- What the raster and tile theories use ---- *)

Theorem mask_none = mask_none
Theorem mask_ne = mask_ne
Theorem mask_bit = mask_bit
Theorem bits_sum = bits_sum
Theorem count_le = count_le
Theorem count_pos = count_pos
Theorem covers_at_box = covers_at_box
Theorem el_samples = el_samples
Theorem wound_run = wound_run
Theorem inside_w = inside_w
Theorem area_w = area_w
Theorem b2w_or = b2w_or
Theorem b2w_and = b2w_and
