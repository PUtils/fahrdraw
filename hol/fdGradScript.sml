(* fahrdraw's gradients on the kernel: the parts of rk_fill run, each against the specification's arithmetic. The linear
   gradient's projection divided a bit a step (divchain), the radial one's distance a bit a step (sqchain); then the conic one's
   angle, the stops and the paint. *)
Theory fdGrad
Ancestors
  gpuMachine fdSpec fdKernel fdRun logroot integer_word arithmetic
Libs
  wordsLib blastLib intLib

val evc = TOP_DEPTH_CONV (fn t => if is_comb t andalso null (free_vars t) andalso
                                      (type_of t = ``:num`` orelse type_of t = ``:bool``) andalso
                                      not (numSyntax.is_numeral t) then CHANGED_CONV EVAL t else NO_CONV t);
val kss = std_ss ++ simpLib.rewrites (#rewrs (TypeBase.simpls_of ``:thread``));
val run_rw = [bexec_def, eval_def, binop_def, setreg_def, combinTheory.APPLY_UPDATE_THM, gpuMachineTheory.thread_component_equality,
              LET_THM, pairTheory.UNCURRY_DEF];

val dist = prove(``2 * (q * D + r) = (2 * q) * D + 2 * (r:num)``, (rewrite_tac[LEFT_ADD_DISTRIB, MULT_ASSOC]));
val dstep_lem = prove(``0 < (D:num) /\ r < D ==>
   (2 * (q * D + r)) DIV D = 2 * q + (if D <= 2 * r then 1 else 0) /\
   (2 * (q * D + r)) MOD D = (if D <= 2 * r then 2 * r - D else 2 * r)``, (strip_tac >> rewrite_tac[dist] >>
   `!x y. (x * D + y) DIV D = x + y DIV D /\ (x * D + y) MOD D = y MOD D` by
      (rpt gen_tac >> conj_tac >| [irule ADD_DIV_ADD_DIV, irule MOD_TIMES] >> first_assum ACCEPT_TAC) >>
   asm_rewrite_tac[] >> Cases_on `D <= 2 * r` >> asm_rewrite_tac[] >| [
     `2 * r - D < D` by decide_tac >>
     `2 * r = 1 * D + (2 * r - D)` by decide_tac >> pop_assum SUBST1_TAC >> asm_rewrite_tac[] >>
     `(2 * r - D) DIV D = 0 /\ (2 * r - D) MOD D = 2 * r - D` by (conj_tac >| [irule LESS_DIV_EQ_ZERO, irule LESS_MOD] >> first_assum ACCEPT_TAC) >>
     asm_rewrite_tac[] >> decide_tac,
     `2 * r < D` by decide_tac >>
     `(2 * r) DIV D = 0 /\ (2 * r) MOD D = 2 * r` by (conj_tac >| [irule LESS_DIV_EQ_ZERO, irule LESS_MOD] >> first_assum ACCEPT_TAC) >>
     asm_rewrite_tac[ADD_0]]));
val dstep_arith = prove(``0 < (D:num) ==>
   (2 * X) DIV D = 2 * (X DIV D) + (if D <= 2 * (X MOD D) then 1 else 0) /\
   (2 * X) MOD D = (if D <= 2 * (X MOD D) then 2 * (X MOD D) - D else 2 * (X MOD D))``, (strip_tac >> `X DIV D * D + X MOD D = X /\ X MOD D < D` by
     (assume_tac (Q.SPEC `X` (MATCH_MP DIVISION (ASSUME ``0 < (D:num)``))) >> pop_assum (fn th => rewrite_tac[GSYM (CONJUNCT1 th), CONJUNCT2 th])) >>
   qspecl_then [`D`, `X MOD D`, `X DIV D`] mp_tac (Q.GENL [`D`, `r`, `q`] dstep_lem) >> asm_rewrite_tac[]));
val ls_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <=+ n2w b <=> a <= b)``, (simp[wordsTheory.word_ls_n2w]));
val lo_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <+ n2w b <=> a < b)``, (simp[wordsTheory.word_lo_n2w]));
val sub_w = prove(``b <= a /\ a < 4294967296 ==> (n2w a - n2w b : word32) = n2w (a - b)``, (simp[wordsTheory.n2w_sub]));
val add_w = prove(``(n2w a + n2w b : word32) = n2w (a + b)``, (simp[wordsTheory.word_add_n2w]));
val shl1 = prove(``(n2w a : word32) << 1 = n2w (2 * a)``, (simp[wordsTheory.word_lsl_n2w]));
val divstep_run = prove(``th.regs 65 = n2w D /\ th.regs 66 = n2w (X MOD D) /\ th.regs 2 = n2w (X DIV D) /\ 0 < D /\
   D < 2147483648 /\ X DIV D < 2147483648 ==>
   bexec rk_divstep env th m = (th with regs := (2 =+ n2w ((2 * X) DIV D)) ((66 =+ n2w ((2 * X) MOD D)) th.regs), m)``, (strip_tac >> `X MOD D < D` by simp[] >>
   qspecl_then [`D`, `X`] mp_tac (Q.GENL [`D`, `X`] dstep_arith) >> asm_rewrite_tac[] >> strip_tac >>
   `2 * (X MOD D) < 4294967296 /\ 2 * (X DIV D) + 1 < 4294967296 /\ D < 4294967296` by decide_tac >>
   Cases_on `D <= 2 * (X MOD D)` >>
   simp_tac kss (rk_divstep_def :: run_rw) >> CONV_TAC evc >>
   asm_simp_tac kss [shl1, ls_w, sub_w, add_w, b2w_def, combinTheory.APPLY_UPDATE_THM] >>
   rw[gpuMachineTheory.thread_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM]));
val with_same = prove(``(th : thread) with regs := th.regs = th``, (simp[gpuMachineTheory.thread_component_equality]));
val exp_mono = prove(``k < 16 ==> 2 ** k <= 32768``, (strip_tac >> `2 ** k <= 2 ** 15` by simp[EXP_BASE_LE_MONO] >> fs[]));
val divseq = prove(``th.regs 65 = n2w D /\ th.regs 66 = n2w ((N * 2 ** k) MOD D) /\ th.regs 2 = n2w ((N * 2 ** k) DIV D) /\
   0 < D /\ D < 2147483648 /\ N < D /\ k < 16 ==>
   ?r'. bexec (Seq rk_divstep s) env th m = bexec s env (th with regs := r') m /\ r' 65 = th.regs 65 /\
        r' 66 = n2w ((N * 2 ** (k + 1)) MOD D) /\ r' 2 = n2w ((N * 2 ** (k + 1)) DIV D) /\ !r. r <> 2 /\ r <> 66 ==> r' r = th.regs r``, (strip_tac >> `N * 2 ** k < D * 2 ** k` by simp[LT_MULT_RCANCEL] >>
   `(N * 2 ** k) DIV D < 2 ** k` by simp[DIV_LT_X] >> drule exp_mono >> strip_tac >>
   `(N * 2 ** k) DIV D < 2147483648` by decide_tac >>
   qspecl_then [`th`, `D`, `N * 2 ** k`, `env`, `m`] mp_tac (Q.GENL [`th`, `D`, `X`, `env`, `m`] divstep_run) >>
   asm_rewrite_tac[] >> strip_tac >>
   `2 * (N * 2 ** k) = N * 2 ** (k + 1)` by simp[EXP_ADD] >> fs[] >>
   simp[bexec_def] >>
   qexists_tac `(2 =+ n2w ((N * 2 ** (k + 1)) DIV D)) ((66 =+ n2w ((N * 2 ** (k + 1)) MOD D)) th.regs)` >>
   simp[combinTheory.APPLY_UPDATE_THM]));
val divchain = prove(``!n k th. k + n <= 16 /\ th.regs 65 = n2w D /\ th.regs 66 = n2w ((N * 2 ** k) MOD D) /\
   th.regs 2 = n2w ((N * 2 ** k) DIV D) /\ 0 < D /\ D < 2147483648 /\ N < D ==>
   ?r'. bexec (FUNPOW (Seq rk_divstep) n s) env th m = bexec s env (th with regs := r') m /\
        r' 66 = n2w ((N * 2 ** (k + n)) MOD D) /\ r' 2 = n2w ((N * 2 ** (k + n)) DIV D) /\ !r. r <> 2 /\ r <> 66 ==> r' r = th.regs r``, (Induct >- (rpt strip_tac >> qexists_tac `th.regs` >> simp[FUNPOW, with_same]) >>
   rpt strip_tac >> rewrite_tac[FUNPOW_SUC] >> `k < 16` by decide_tac >>
   qspecl_then [`th`, `D`, `N`, `k`, `FUNPOW (Seq rk_divstep) n s`, `env`, `m`] mp_tac
     (Q.GENL [`th`, `D`, `N`, `k`, `s`, `env`, `m`] divseq) >> asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
   first_x_assum (qspecl_then [`k + 1`, `th with regs := r'`] mp_tac) >> simp[] >> strip_tac >>
   qexists_tac `r''` >> `k + 1 + n = k + (n + 1)` by decide_tac >> fs[ADD1] >>
   rpt strip_tac >> fs[]));
val root_fact = prove(``ROOT 2 n * ROOT 2 n <= n /\ n < SUC (ROOT 2 n) * SUC (ROOT 2 n)``, (mp_tac (Q.SPECL [`n`, `ROOT 2 n`] (MATCH_MP logrootTheory.ROOT_THM (DECIDE ``0 < 2n``))) >> rewrite_tac[EXP_2]));
val root_le = prove(``m * m <= n <=> m <= ROOT 2 n``, (strip_assume_tac (Q.SPEC `n` (Q.GEN `n` root_fact)) >> qabbrev_tac `R = ROOT 2 n` >> eq_tac >> strip_tac >| [
     CCONTR_TAC >> `SUC R <= m` by decide_tac >> `SUC R * SUC R <= m * m` by (irule LESS_MONO_MULT2 >> asm_rewrite_tac[]) >>
     decide_tac,
     `m * m <= R * R` by (irule LESS_MONO_MULT2 >> asm_rewrite_tac[]) >> decide_tac]));
val root_small = prove(``n < 2147483648 ==> ROOT 2 n <= 46340``, (strip_tac >> CCONTR_TAC >> `46341 <= ROOT 2 n` by decide_tac >>
   `46341 * 46341 <= n` by (rewrite_tac[root_le] >> asm_rewrite_tac[]) >> fs[]));
val sq_ab = prove(``0 < (B:num) /\ (!y. y * B <= R <=> y <= a * 2 + b) /\ b < 2 ==>
   (((a * 2 + 1) * B <= R) <=> b = 1) /\ (a * 2 + b) * B = (if b = 1 then (a * 2 + 1) * B else (a * 2) * B)``, (strip_tac >> asm_rewrite_tac[] >> `b = 0 \/ b = 1` by decide_tac >> asm_rewrite_tac[] >> simp[]));
val mul_w = prove(``(n2w a * n2w b : word32) = n2w (a * b)``, (simp[wordsTheory.word_mul_n2w]));
val A1 = prove(``(x:word32) >>> k = n2w (w2n x DIV 2 ** k)``, (ONCE_REWRITE_TAC [GSYM wordsTheory.w2n_11] >> REWRITE_TAC [wordsTheory.w2n_lsr, wordsTheory.w2n_n2w] >>
   CONV_TAC SYM_CONV >> irule LESS_MOD >> irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n x` >>
   REWRITE_TAC [wordsTheory.w2n_lt] >> irule DIV_LESS_EQ >> simp[]));
val lsr1 = prove(``a < 4294967296 ==> (n2w a : word32) >>> 1 = n2w (a DIV 2)``, (rw[A1]));
val sqstep_run = prove(``th.regs 2 = n2w ((a * 2) * B) /\ th.regs 67 = n2w B /\ th.regs 69 = n2w D2 /\ D2 < 2147483648 /\
   0 < B /\ B <= 32768 /\ (a * 2 + 1) * B < 65536 /\ b < 2 /\ (!y. y * B <= ROOT 2 D2 <=> y <= a * 2 + b) ==>
   bexec rk_sqstep env th m =
     (th with regs := (67 =+ n2w (B DIV 2)) ((2 =+ n2w ((a * 2 + b) * B)) ((68 =+ n2w ((a * 2 + 1) * B)) th.regs)), m)``, (strip_tac >> qspecl_then [`B`, `ROOT 2 D2`, `a`, `b`] mp_tac (Q.GENL [`B`, `R`, `a`, `b`] sq_ab) >> asm_rewrite_tac[] >> strip_tac >>
   `(a * 2) * B + B = (a * 2 + 1) * B` by rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1] >>
   `(a * 2 + 1) * B * ((a * 2 + 1) * B) < 4294967296` by
      (`(a * 2 + 1) * B <= 65535` by decide_tac >>
       `(a * 2 + 1) * B * ((a * 2 + 1) * B) <= 65535 * 65535` by (irule LESS_MONO_MULT2 >> asm_rewrite_tac[]) >> fs[]) >>
   `((a * 2 + 1) * B * ((a * 2 + 1) * B) <= D2 <=> b = 1)` by (rewrite_tac[root_le] >> asm_rewrite_tac[]) >>
   `D2 < 4294967296 /\ B < 4294967296` by decide_tac >>
   simp_tac kss (rk_sqstep_def :: run_rw) >> CONV_TAC evc >>
   asm_simp_tac kss [add_w, mul_w, ls_w, lsr1, b2w_def] >>
   Cases_on `b = 1` >> asm_simp_tac kss [] >>
   rw[gpuMachineTheory.thread_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> fs[A1] >>
   `b = 0` by decide_tac >> fs[] >> rw[] >> fs[]));
val sq_bound = prove(``a * 2 * B <= (R:num) /\ R <= 46340 /\ B = (2:num) ** e /\ e < 16 ==> a * 2 * B + B < 65536``, (strip_tac >> Cases_on `e = 15` >| [
     `B = 32768` by (rw[] >> EVAL_TAC) >> qpat_x_assum `a * 2 * B <= R` mp_tac >> qpat_x_assum `R <= 46340` mp_tac >>
       qpat_x_assum `B = 32768` SUBST1_TAC >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC,
     `e <= 14` by decide_tac >> `(2:num) ** e <= 2 ** 14` by simp[EXP_BASE_LE_MONO] >>
     `B <= 16384` by (qpat_x_assum `B = _` SUBST1_TAC >> fs[]) >>
     qpat_x_assum `a * 2 * B <= R` mp_tac >> qpat_x_assum `R <= 46340` mp_tac >> qpat_x_assum `B <= 16384` mp_tac >>
     rpt (pop_assum kall_tac) >> qspec_tac (`a * 2 * B`, `P`) >> intLib.ARITH_TAC]));
val int_rng = prove(``ABS (NUM:int) <= 2147352578 /\ 0 <= (DEN:int) /\ DEN <= 2147352578 ==>
   INT_MIN (:32) <= NUM /\ NUM <= INT_MAX (:32) /\ INT_MIN (:32) <= DEN /\ DEN <= INT_MAX (:32) /\ INT_MIN (:32) <= (0:int) /\ (0:int) <= INT_MAX (:32)``, (rw[wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def] >> intLib.ARITH_TAC));
val sqseq = prove(``th.regs 2 = n2w ((R DIV 2 ** (e + 1)) * 2 ** (e + 1)) /\ th.regs 67 = n2w (2 ** e) /\ th.regs 69 = n2w D2 /\
   R = ROOT 2 D2 /\ D2 < 2147483648 /\ e < 16 ==>
   ?r'. bexec (Seq rk_sqstep s) env th m = bexec s env (th with regs := r') m /\ r' 69 = th.regs 69 /\
        r' 2 = n2w ((R DIV 2 ** e) * 2 ** e) /\ r' 67 = n2w (2 ** e DIV 2) /\ !r. r <> 2 /\ r <> 67 /\ r <> 68 ==> r' r = th.regs r``,
  (strip_tac >> qabbrev_tac `B = (2:num) ** e` >> `0 < B` by simp[Abbr `B`] >> `B <= 32768` by (simp[Abbr `B`] >> irule exp_mono >> simp[])) >>
  (`(2:num) ** (e + 1) = (B:num) * 2` by simp[Abbr `B`, EXP_ADD]) >>
  (`R DIV ((B:num) * 2) = (R DIV B) DIV 2` by simp[DIV_DIV_DIV_MULT]) >>
  (`R DIV B = (R DIV B) DIV 2 * 2 + (R DIV B) MOD 2 /\ (R DIV B) MOD 2 < 2` by (ACCEPT_TAC (Q.SPEC `R DIV B` (MATCH_MP DIVISION (DECIDE ``0 < 2n``))))) >>
  (qabbrev_tac `a = (R DIV B) DIV 2` >> qabbrev_tac `b = (R DIV B) MOD 2`) >>
  (`!y. y * B <= R <=> y <= a * 2 + b` by (gen_tac >> qpat_x_assum `R DIV B = _` (SUBST1_TAC o SYM) >> simp[X_LE_DIV])) >>
  (`R <= 46340` by (qpat_x_assum `R = _` SUBST1_TAC >> irule root_small >> simp[])) >>
  (`(a * 2) * B <= R` by (first_x_assum (qspec_then `a * 2` mp_tac) >> decide_tac)) >>
  (`(a * 2 + 1) * B = a * 2 * B + B` by rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1]) >>
  (`(a * 2 + 1) * B < 65536` by (pop_assum SUBST1_TAC >> qspecl_then [`a`, `B`, `R`, `e`] mp_tac (Q.GENL [`a`, `B`, `R`, `e`] sq_bound) >>
     impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `B`]) >> simp[])) >>
  (qspecl_then [`th`, `a`, `B`, `D2`, `b`, `env`, `m`] mp_tac (Q.GENL [`th`, `a`, `B`, `D2`, `b`, `env`, `m`] sqstep_run)) >>
  (`th.regs 2 = n2w ((a * 2) * B)` by (qpat_x_assum `th.regs 2 = _` SUBST1_TAC >> AP_TERM_TAC >>
      qpat_x_assum `(2:num) ** (e + 1) = _` (fn t => rewrite_tac[t]) >> qpat_x_assum `R DIV (_ * 2) = _` (fn t => rewrite_tac[t]) >>
      qunabbrev_tac `a` >> simp[])) >>
  (qpat_x_assum `R = _` (SUBST_ALL_TAC o SYM)) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC))) >>
  (strip_tac >> simp[bexec_def]) >>
  (qexists_tac `(67 =+ n2w (B DIV 2)) ((2 =+ n2w ((a * 2 + b) * B)) ((68 =+ n2w ((a * 2 + 1) * B)) th.regs))`) >>
  (simp[combinTheory.APPLY_UPDATE_THM] >> qpat_x_assum `R DIV B = _` (fn th => rewrite_tac[GSYM th])));
val sqchain = prove(``!n f th. n <= f /\ f <= 16 /\ th.regs 2 = n2w ((R DIV 2 ** f) * 2 ** f) /\ th.regs 67 = n2w (2 ** f DIV 2) /\
   th.regs 69 = n2w D2 /\ R = ROOT 2 D2 /\ D2 < 2147483648 ==>
   ?r'. bexec (FUNPOW (Seq rk_sqstep) n s) env th m = bexec s env (th with regs := r') m /\
        r' 2 = n2w ((R DIV 2 ** (f - n)) * 2 ** (f - n)) /\ !r. r <> 2 /\ r <> 67 /\ r <> 68 ==> r' r = th.regs r``, (Induct >- (rpt strip_tac >> qexists_tac `th.regs` >> simp[FUNPOW, with_same]) >>
   rpt strip_tac >> rewrite_tac[FUNPOW_SUC] >> `?e. f = e + 1` by (qexists_tac `f - 1` >> decide_tac) >>
   `e < 16 /\ 2 ** f DIV 2 = 2 ** e` by (simp[EXP_ADD] >> simp[MULT_DIV]) >>
   qspecl_then [`th`, `R`, `e`, `D2`, `FUNPOW (Seq rk_sqstep) n s`, `env`, `m`] mp_tac
     (Q.GENL [`th`, `R`, `e`, `D2`, `s`, `env`, `m`] sqseq) >> impl_tac >- fs[] >> strip_tac >> asm_rewrite_tac[] >>
   first_x_assum (qspecl_then [`e`, `th with regs := r'`] mp_tac) >> impl_tac >- (fs[] >> decide_tac) >> strip_tac >>
   qexists_tac `r''` >> `e + 1 - SUC n = e - n` by decide_tac >> pop_assum (fn th => rewrite_tac[th]) >> fs[] >> rpt strip_tac >> fs[]));
val fun16 = prove(``FUNPOW (Seq x) 16 s =
   Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x (Seq x s)))))))))))))))``, (EVAL_TAC));
val i2w_sub = prove(``(i2w a - i2w b : 'a word) = i2w (a - b)``, (`a = (a - b) + b` by intLib.ARITH_TAC >> pop_assum (fn th => CONV_TAC (LAND_CONV (LAND_CONV (REWRITE_CONV [Once th])))) >>
   rewrite_tac[GSYM integer_wordTheory.word_i2w_add, wordsTheory.WORD_ADD_SUB]));
val prod_bound = prove(``ABS (x:int) <= 32767 /\ ABS y <= 32767 ==> ABS (x * y) <= 1073676289``, (rw[GSYM integerTheory.INT_ABS_MUL] >>
   `?n. ABS x = &n` by metis_tac[integerTheory.INT_ABS_POS, integerTheory.NUM_POSINT_EXISTS] >>
   `?k. ABS y = &k` by metis_tac[integerTheory.INT_ABS_POS, integerTheory.NUM_POSINT_EXISTS] >>
   fs[integerTheory.INT_MUL, integerTheory.INT_LE] >>
   `n * k <= 32767 * 32767` by (irule LESS_MONO_MULT2 >> simp[]) >> fs[]));
val in_range = prove(``ABS (i:int) <= 2147352578 ==> INT_MIN (:32) <= i /\ i <= INT_MAX (:32)``, (rw[wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def] >> intLib.ARITH_TAC));
val wlt = prove(``INT_MIN (:32) <= a /\ a <= INT_MAX (:32) /\ INT_MIN (:32) <= b /\ b <= INT_MAX (:32) ==>
   ((i2w a : word32) < i2w b <=> a < b) /\ ((i2w a : word32) <= i2w b <=> a <= b) /\ ((i2w a : word32) = i2w b <=> a = b)``, (strip_tac >> rw[integer_wordTheory.WORD_LTi, integer_wordTheory.WORD_LEi, integer_wordTheory.w2i_i2w] >>
   eq_tac >> rw[] >> metis_tac[INST_TYPE [alpha |-> ``:32``] integer_wordTheory.w2i_i2w]));
(* The linear gradient's two products, as integers. *)
val lin_w = prove(``a < 32768 /\ b < 32768 /\ c < 32768 /\ d < 32768 /\ x < 32768 /\ y < 32768 ==>
   let FX = &c - &a : int in let FY = &d - &b : int in let NUM = (&x - &a) * FX + (&y - &b) * FY in let DEN = FX * FX + FY * FY in
   (n2w c - n2w a : word32) = i2w FX /\ (n2w d - n2w b : word32) = i2w FY /\
   ((n2w x - n2w a) * i2w FX + (n2w y - n2w b) * i2w FY : word32) = i2w NUM /\ (i2w FX * i2w FX + i2w FY * i2w FY : word32) = i2w DEN /\
   ABS NUM <= 2147352578 /\ 0 <= DEN /\ DEN <= 2147352578``, (strip_tac >> simp_tac std_ss [LET_THM] >>
   rewrite_tac [GSYM integer_wordTheory.i2w_pos, i2w_sub, integer_wordTheory.word_i2w_mul, integer_wordTheory.word_i2w_add] >>
   `ABS (&c - &a : int) <= 32767 /\ ABS (&d - &b : int) <= 32767 /\ ABS (&x - &a : int) <= 32767 /\ ABS (&y - &b : int) <= 32767`
      by (rw[] >> intLib.ARITH_TAC) >>
   `ABS ((&x - &a) * (&c - &a) : int) <= 1073676289 /\ ABS ((&y - &b) * (&d - &b) : int) <= 1073676289 /\
    ABS ((&c - &a) * (&c - &a) : int) <= 1073676289 /\ ABS ((&d - &b) * (&d - &b) : int) <= 1073676289` by metis_tac[prod_bound] >>
   `0 <= (&c - &a) * (&c - &a) : int /\ 0 <= (&d - &b) * (&d - &b) : int` by rw[integerTheory.INT_LE_SQUARE] >>
   rpt conj_tac >> intLib.ARITH_TAC));
val lin_num = prove(``0 < (N:num) /\ N < D ==> Num ((&N * 65536) / &D : int) = (N * 65536) DIV D``, (strip_tac >> `(&N * 65536 : int) = &(N * 65536)` by simp[integerTheory.INT_MUL] >> pop_assum SUBST1_TAC >>
   `(&D : int) <> 0` by simp[] >> simp[integerTheory.INT_DIV]));
val linear_run = prove(``th.regs 55 = n2w a /\ th.regs 56 = n2w b /\ th.regs 57 = n2w c /\ th.regs 58 = n2w d /\
   th.regs 17 = n2w x /\ th.regs 16 = n2w y /\ a < 32768 /\ b < 32768 /\ c < 32768 /\ d < 32768 /\ x < 32768 /\ y < 32768 ==>
   ?r'. bexec rk_linear env th m = (th with regs := r', m) /\
     r' 61 = n2w (let FX = &c - &a : int in let FY = &d - &b in let NUM = (&x - &a) * FX + (&y - &b) * FY in
                  let DEN = FX * FX + FY * FY in
                    if NUM <= 0 then 0 else if DEN <= NUM then 65536 else Num ((NUM * 65536) / DEN)) /\
     !r. r <> 2 /\ ~(61 <= r /\ r <= 66) ==> r' r = th.regs r``,
  (strip_tac >> qspecl_then [`a`, `b`, `c`, `d`, `x`, `y`] mp_tac (Q.GENL [`a`, `b`, `c`, `d`, `x`, `y`] lin_w)) >>
  (asm_rewrite_tac[] >> simp_tac std_ss [LET_THM]) >>
  (qabbrev_tac `FX = &c - &a : int` >> qabbrev_tac `FY = &d - &b : int`) >>
  (qabbrev_tac `NUM = (&x - &a) * FX + (&y - &b) * FY : int` >> qabbrev_tac `DEN = FX * FX + FY * FY : int` >> strip_tac) >>
  (rewrite_tac[rk_linear_def, GSYM fun16]) >>
  (simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: combinTheory.APPLY_UPDATE_THM :: LET_THM :: pairTheory.UNCURRY_DEF :: [])) >>
  (asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]) >>
  (`INT_MIN (:32) = -2147483648 /\ INT_MAX (:32) = 2147483647` by EVAL_TAC) >>
  (`INT_MIN (:32) <= NUM /\ NUM <= INT_MAX (:32) /\ INT_MIN (:32) <= DEN /\ DEN <= INT_MAX (:32) /\ INT_MIN (:32) <= (0:int) /\ (0:int) <= INT_MAX (:32)` by (irule int_rng >> asm_rewrite_tac[])) >>
  (`((i2w NUM : word32) <= 0w <=> NUM <= 0)` by (`(0w:word32) = i2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
      qspecl_then [`NUM`, `0:int`] mp_tac (Q.GENL [`a`, `b`] wlt) >> impl_tac >- asm_rewrite_tac[] >> simp[])) >>
  (`!p. (b2w p <> (0w:word32)) = p` by (rw[b2w_def]) >> asm_rewrite_tac[]) >>
  (Cases_on `NUM <= 0` >> asm_rewrite_tac[] >- (simp_tac kss [] >> qexists_tac `(61 =+ 0w) ((65 =+ i2w DEN) ((64 =+ i2w NUM) ((63 =+ i2w FY) ((62 =+ i2w FX) th.regs))))` >>
      simp[combinTheory.APPLY_UPDATE_THM])) >>
  (`?N. NUM = &N` by (irule integerTheory.NUM_POSINT_EXISTS >> intLib.ARITH_TAC)) >>
  (`?D. DEN = &D` by (irule integerTheory.NUM_POSINT_EXISTS >> asm_rewrite_tac[])) >>
  (`N < 2147483648 /\ D < 2147483648 /\ 0 < N` by (fs[integerTheory.INT_ABS_LE] >> intLib.ARITH_TAC)) >>
  (asm_rewrite_tac[] >> rewrite_tac[integer_wordTheory.i2w_pos] >>
    `N < 4294967296 /\ D < 4294967296` by decide_tac >> asm_simp_tac std_ss [ls_w, integerTheory.INT_LE]) >>
  (Cases_on `D <= N` >> asm_rewrite_tac[] >- (simp_tac kss [] >> qexists_tac `(61 =+ 0x10000w) ((65 =+ n2w D) ((64 =+ n2w N) ((63 =+ i2w FY) ((62 =+ i2w FX) th.regs))))` >>
      simp[combinTheory.APPLY_UPDATE_THM] >> EVAL_TAC)) >>
  (qmatch_goalsub_abbrev_tac `bexec _ env TH m`) >>
  (mp_tac (Q.SPECL [`16`, `0`, `TH`] (Q.INST [`s` |-> `Set 61 (Reg 2)`] divchain))) >>
  (impl_tac >- (simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> simp[LESS_MOD, LESS_DIV_EQ_ZERO])) >>
  (strip_tac >> asm_rewrite_tac[] >> simp_tac kss (bexec_def :: eval_def :: setreg_def :: [])) >>
  (qexists_tac `(61 =+ r' 2) r'` >> simp[combinTheory.APPLY_UPDATE_THM]) >>
  (simp[Abbr `TH`, gpuMachineTheory.thread_component_equality, combinTheory.APPLY_UPDATE_THM] >> rw[]));
val udiv_n2w = prove(``0 < w /\ a < 4294967296 /\ w < 4294967296 ==> udiv (n2w a) (n2w w : word32) = n2w (a DIV w)``, (rw[udiv_def, wordsTheory.word_div_def] >> fs[]));
val rad_w = prove(``a < 32768 /\ b < 32768 /\ x < 32768 /\ y < 32768 ==>
   let EX = &x - &a : int in let EY = &y - &b : int in let D = EX * EX + EY * EY in
   (n2w x - n2w a : word32) = i2w EX /\ (n2w y - n2w b : word32) = i2w EY /\
   (i2w EX * i2w EX + i2w EY * i2w EY : word32) = i2w D /\ 0 <= D /\ D <= 2147352578``, (strip_tac >> simp_tac std_ss [LET_THM] >>
   rewrite_tac [GSYM integer_wordTheory.i2w_pos, i2w_sub, integer_wordTheory.word_i2w_mul, integer_wordTheory.word_i2w_add] >>
   `ABS (&x - &a : int) <= 32767 /\ ABS (&y - &b : int) <= 32767` by (rw[] >> intLib.ARITH_TAC) >>
   `ABS ((&x - &a) * (&x - &a) : int) <= 1073676289 /\ ABS ((&y - &b) * (&y - &b) : int) <= 1073676289` by metis_tac[prod_bound] >>
   `0 <= (&x - &a) * (&x - &a) : int /\ 0 <= (&y - &b) * (&y - &b) : int` by rw[integerTheory.INT_LE_SQUARE] >>
   rpt conj_tac >> intLib.ARITH_TAC));
val radial_run = prove(``th.regs 55 = n2w a /\ th.regs 56 = n2w b /\ th.regs 57 = n2w c /\
   th.regs 17 = n2w x /\ th.regs 16 = n2w y /\ a < 32768 /\ b < 32768 /\ 0 < c /\ c < 32768 /\ x < 32768 /\ y < 32768 ==>
   ?r'. bexec rk_radial env th m = (th with regs := r', m) /\
     r' 61 = n2w (let r = ROOT 2 (Num ((&x - &a) * (&x - &a) + (&y - &b) * (&y - &b) : int)) in if c <= r then 65536 else (r * 65536) DIV c) /\
     !r. r <> 2 /\ ~(61 <= r /\ r <= 69) ==> r' r = th.regs r``,
  (strip_tac >> qspecl_then [`a`, `b`, `x`, `y`] mp_tac (Q.GENL [`a`, `b`, `x`, `y`] rad_w)) >>
  (asm_rewrite_tac[] >> simp_tac std_ss [LET_THM]) >>
  (qabbrev_tac `EX = &x - &a : int` >> qabbrev_tac `EY = &y - &b : int` >> qabbrev_tac `DI = EX * EX + EY * EY : int` >> strip_tac) >>
  (`?D2. DI = &D2` by (irule integerTheory.NUM_POSINT_EXISTS >> asm_rewrite_tac[])) >>
  (`D2 < 2147483648` by (qpat_x_assum `DI <= _` mp_tac >> asm_rewrite_tac[integerTheory.INT_LE] >> decide_tac)) >>
  (asm_rewrite_tac[integerTheory.NUM_OF_INT]) >>
  (qabbrev_tac `R = ROOT 2 D2`) >>
  (`R <= 46340` by (qunabbrev_tac `R` >> irule root_small >> asm_rewrite_tac[])) >>
  (rewrite_tac[rk_radial_def, GSYM fun16]) >>
  (simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: combinTheory.APPLY_UPDATE_THM :: LET_THM :: pairTheory.UNCURRY_DEF :: [])) >>
  (asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, integer_wordTheory.i2w_pos]) >>
  (qmatch_goalsub_abbrev_tac `bexec _ env TH m`) >>
  (mp_tac (Q.SPECL [`16`, `16`, `TH`] (Q.INST [`s` |-> `If (Bin ULe (Reg 57) (Reg 2)) (Set 61 (Const 65536w)) (Set 61 (Bin UDiv (Bin IShl (Reg 2) (Const 16w)) (Reg 57)))`] sqchain))) >>
  (impl_tac >- (simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> `R DIV 65536 = 0` by simp[LESS_DIV_EQ_ZERO] >> simp[])) >>
  (strip_tac >> asm_rewrite_tac[] >> simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: []) >> CONV_TAC evc) >>
  (`R < 4294967296 /\ c < 4294967296 /\ R * 65536 < 4294967296` by decide_tac) >>
  (`r' 57 = n2w c` by (qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `57` mp_tac) >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM])) >>
  (asm_simp_tac kss [ls_w, b2w_def, wordsTheory.word_lsl_n2w, udiv_n2w]) >>
  (Cases_on `c <= R` >> asm_simp_tac kss [] >> CONV_TAC evc >> asm_simp_tac kss [udiv_n2w] >>
    qmatch_goalsub_abbrev_tac `TH with regs := RR` >> qexists_tac `RR` >>
    simp[Abbr `TH`, Abbr `RR`, gpuMachineTheory.thread_component_equality, combinTheory.APPLY_UPDATE_THM] >>
    rw[] >> fs[Abbr `TH`, combinTheory.APPLY_UPDATE_THM]));
val and16 = prove(``(w:word32) && 65535w = n2w (w2n w MOD 65536)``, (Cases_on `w` >> `(65535w : word32) = n2w (2 ** 16 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
   rewrite_tac[wordsTheory.WORD_AND_EXP_SUB1] >> simp[]));
val and255 = prove(``(w:word32) && 255w = n2w (w2n w MOD 256)``, (Cases_on `w` >> `(255w : word32) = n2w (2 ** 8 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
   rewrite_tac[wordsTheory.WORD_AND_EXP_SUB1] >> simp[]));
val mod32_16 = prove(``(X:int) % 4294967296 % 65536 = X % 65536``, (qspec_then `X` mp_tac (MATCH_MP integerTheory.INT_DIVISION (intLib.ARITH_PROVE ``(4294967296:int) <> 0``)) >> strip_tac >>
   qabbrev_tac `Q = X / 4294967296` >> qabbrev_tac `R = X % 4294967296` >>
   qpat_x_assum `X = _` SUBST1_TAC >>
   `Q * 4294967296 = (Q * 65536) * 65536 : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
   CONV_TAC SYM_CONV >> irule integerTheory.INT_MOD_ADD_MULTIPLES >> intLib.ARITH_TAC));
val mask_i2w = prove(``(i2w X : word32) && 65535w = n2w (Num (X % 65536))``, (rewrite_tac[and16] >> AP_TERM_TAC >> qabbrev_tac `n = w2n (i2w X : word32)` >>
   `&n = X % 4294967296` by (simp[Abbr `n`, integer_wordTheory.w2n_i2w] >> EVAL_TAC) >>
   `&(n MOD 65536) = &n % 65536` by (mp_tac (Q.SPECL [`n`, `65536`] integerTheory.INT_MOD) >> simp[]) >>
   `&(n MOD 65536) = X % 65536` by asm_rewrite_tac[mod32_16] >>
   qpat_x_assum `&(n MOD 65536) = X % 65536` (SUBST1_TAC o SYM) >> simp[integerTheory.NUM_OF_INT]));
val asr8 = prove(``ABS (V:int) <= 2147352578 ==> (i2w V : word32) >> 8 = i2w (V / 256)``, (strip_tac >> drule in_range >> strip_tac >>
   mp_tac (INST_TYPE [alpha |-> ``:32``] (Q.SPECL [`8`, `V`] integer_wordTheory.i2w_DIV)) >> simp[]));
val srcbuf_def = Define `srcbuf env (m : aloc -> word32) (src : word32 list) <=>
  2 < LENGTH env.handles /\ env.sizes (EL 2 env.handles) = LENGTH src /\ LENGTH src < 4294967296 /\
  !i. i < LENGTH src ==> m (G (EL 2 env.handles) i) = EL i src`;
val load_src = prove(``srcbuf env m src /\ j < LENGTH src ==>
   (!th. resolve env th (Buf 2) (w2n (n2w j : word32)) = SOME (G (EL 2 env.handles) j)) /\ m (G (EL 2 env.handles) j) = EL j src``, (rw[srcbuf_def, resolve_def] >> `j < 4294967296` by decide_tac >> simp[]));
val i2w_num = prove(``(n2w n : word32) = i2w (&n)``, (rewrite_tac[integer_wordTheory.i2w_pos]));
val abs_pos = prove(``0 <= (E:int) ==> (i2w E : word32) = n2w (Num (ABS E))``, (strip_tac >> `ABS E = E` by intLib.ARITH_TAC >> asm_rewrite_tac[] >>
   `E = &Num E` by simp[integerTheory.INT_OF_NUM] >> pop_assum (fn t => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [t]))) >>
   rewrite_tac[integer_wordTheory.i2w_pos]));
val abs_neg = prove(``~(0 <= (E:int)) ==> (0w - i2w E : word32) = n2w (Num (ABS E))``, (strip_tac >> `ABS E = -E /\ 0 <= -E` by intLib.ARITH_TAC >> asm_rewrite_tac[] >>
   `(0w : word32) = i2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[i2w_sub] >>
   `0 - E = &Num (-E)` by (simp[integerTheory.INT_OF_NUM] >> intLib.ARITH_TAC) >> asm_rewrite_tac[integer_wordTheory.i2w_pos]));
val abs_le = prove(``ABS (E:int) <= 32767 ==> Num (ABS E) <= 32767``, (strip_tac >> `0 <= ABS E` by intLib.ARITH_TAC >> `&Num (ABS E) = ABS E` by metis_tac[integerTheory.INT_OF_NUM] >>
   `&Num (ABS E) <= (32767:int)` by asm_rewrite_tac[] >> fs[integerTheory.INT_LE]));
val u_le = prove(``(if AX + AY = 0 then 0 else (AY * 65536) DIV (AX + AY)) <= (65536:num)``, (rw[] >> simp[DIV_LE_X] >> decide_tac));
val abs_stmt = prove(``ABS (w2i (th.regs r : word32)) <= 32767 ==>
   bexec (If (Bin SLe (Const 0w) (Reg r)) (Set d (Reg r)) (Set d (Bin ISub (Const 0w) (Reg r)))) env th m =
   (th with regs := (d =+ n2w (Num (ABS (w2i (th.regs r))))) th.regs, m)``, (strip_tac >> qabbrev_tac `E = w2i (th.regs r : word32)` >>
   `th.regs r = i2w E` by simp[Abbr `E`, integer_wordTheory.i2w_w2i] >>
   simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: b2w_def :: []) >> asm_rewrite_tac[] >>
   `((0w:word32) <= i2w E <=> 0 <= E)` by (simp[Abbr `E`, integer_wordTheory.WORD_LEi, integer_wordTheory.w2i_i2w] >> EVAL_TAC) >>
   asm_rewrite_tac[] >> Cases_on `0 <= E` >> asm_simp_tac kss [abs_pos, abs_neg] >> EVAL_TAC));
val u_stmt = prove(``th.regs 70 = n2w AX /\ th.regs 71 = n2w AY /\ AX <= 32767 /\ AY <= 32767 ==>
   bexec (If (Bin IEq (Bin IAdd (Reg 70) (Reg 71)) (Const 0w)) (Set 72 (Const 0w))
            (Set 72 (Bin UDiv (Bin IShl (Reg 71) (Const 16w)) (Bin IAdd (Reg 70) (Reg 71))))) env th m =
   (th with regs := (72 =+ n2w (if AX + AY = 0 then 0 else (AY * 65536) DIV (AX + AY))) th.regs, m)``, (strip_tac >> simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: b2w_def :: []) >> asm_rewrite_tac[] >> CONV_TAC evc >>
   `AX + AY < 4294967296 /\ AY * 65536 < 4294967296` by decide_tac >>
   asm_simp_tac kss [add_w, wordsTheory.n2w_11, wordsTheory.word_lsl_n2w] >> CONV_TAC evc >>
   Cases_on `AX + AY = 0` >> asm_simp_tac kss [udiv_n2w] >> TRY EVAL_TAC >>
   `(n2w (AX + AY) : word32) <> 0w` by fs[] >> fs[] >> `0 < AX + AY` by decide_tac >> simp[udiv_n2w]));
val b2w_ne = prove(``!p. (b2w p <> (0w:word32)) = p``, (rw[b2w_def]));
val sgn_w = prove(``ABS (E:int) <= 32767 ==> (((0w:word32) <= i2w E) <=> 0 <= E) /\ (((i2w E : word32) < 0w) <=> E < 0)``, (strip_tac >> `(0w:word32) = i2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
   `INT_MIN (:32) <= E /\ E <= INT_MAX (:32) /\ INT_MIN (:32) <= (0:int) /\ (0:int) <= INT_MAX (:32)` by
      (rw[wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def] >> intLib.ARITH_TAC) >>
   metis_tac[wlt]));
val nn_w = prove(``n < 2147483648 ==> ((0w:word32) <= n2w n) /\ ~((n2w n : word32) < 0w)``, (strip_tac >> rewrite_tac[i2w_num] >> `ABS (&n : int) <= 2147352578 \/ T` by simp[] >>
   `(0w:word32) = i2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
   `INT_MIN (:32) <= (&n:int) /\ (&n:int) <= INT_MAX (:32) /\ INT_MIN (:32) <= (0:int) /\ (0:int) <= INT_MAX (:32)` by
      (rw[wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def] >> intLib.ARITH_TAC) >>
   metis_tac[wlt, integerTheory.INT_POS, integerTheory.INT_NOT_LT]));
val u_w = prove(``AX <= 32767 /\ AY <= 32767 ==>
   (((n2w (AX + AY) : word32) = 0w) <=> AX + AY = 0) /\ (n2w AY : word32) << 16 = n2w (AY * 65536) /\
   (if AX + AY = 0 then 0w else udiv (n2w (AY * 65536)) (n2w (AX + AY) : word32)) =
     n2w (if AX + AY = 0 then 0 else (AY * 65536) DIV (AX + AY))``, (strip_tac >> `AX + AY < 4294967296 /\ AY * 65536 < 4294967296` by decide_tac >>
   rpt conj_tac >- simp[wordsTheory.n2w_11] >- simp[wordsTheory.word_lsl_n2w] >>
   rw[] >> `0 < AX + AY` by decide_tac >> simp[udiv_n2w]));
val jf_w = prove(``U <= 65536 /\ tn <= 256 ==>
   (n2w U * n2w tn : word32) >>> 16 = n2w ((U * tn) DIV 65536) /\
   ((n2w U * n2w tn : word32) >>> 8) && 255w = n2w (((U * tn) DIV 256) MOD 256) /\ (U * tn) DIV 65536 <= tn``, (strip_tac >> `U * tn <= 65536 * 256` by (irule LESS_MONO_MULT2 >> simp[]) >> `U * tn < 4294967296` by decide_tac >>
   simp[mul_w, A1, and255] >> `(U * tn) DIV 256 < 4294967296` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `U * tn` >> simp[DIV_LESS_EQ]) >>
   simp[] >> simp[DIV_LE_X] >> `U * tn <= 65536 * tn` by simp[] >> decide_tac));
val u_w2 = prove(``AX <= 32767 /\ AY <= 32767 ==>
   udiv (n2w (AY * 65536)) (n2w (AX + AY) + b2w (AX + AY = 0) : word32) = n2w (if AX + AY = 0 then 0 else (AY * 65536) DIV (AX + AY))``, (strip_tac >> `AX + AY < 4294967296 /\ AY * 65536 < 4294967296` by decide_tac >> Cases_on `AX + AY = 0` >> asm_simp_tac std_ss [b2w_def] >| [
     `AY = 0 /\ AX = 0` by decide_tac >> asm_simp_tac std_ss [] >> EVAL_TAC,
     simp[wordsTheory.WORD_ADD_0] >> `0 < AX + AY` by decide_tac >> simp[udiv_n2w]]));
val w2n_mod16 = prove(``w2n (i2w X : word32) MOD 65536 = Num (X % 65536)``, (qabbrev_tac `n = w2n (i2w X : word32)` >>
   `&n = X % 4294967296` by (simp[Abbr `n`, integer_wordTheory.w2n_i2w] >> EVAL_TAC) >>
   `&(n MOD 65536) = &n % 65536` by (mp_tac (Q.SPECL [`n`, `65536`] integerTheory.INT_MOD) >> simp[]) >>
   `&(n MOD 65536) = X % 65536` by asm_rewrite_tac[mod32_16] >>
   qpat_x_assum `&(n MOD 65536) = X % 65536` (SUBST1_TAC o SYM) >> simp[integerTheory.NUM_OF_INT]));
val asr_bnd = prove(``F' < 256 ==> ABS ((&(x MOD 65536) - &(y MOD 65536)) * &F' : int) <= 2147352578``,
  (strip_tac) >>
  (`(&(x MOD 65536) - &(y MOD 65536)) * &F' = &(x MOD 65536 * F') - &(y MOD 65536 * F') : int` by
      simp[integerTheory.INT_SUB_RDISTRIB, integerTheory.INT_MUL]) >>
  (pop_assum SUBST1_TAC) >>
  (`x MOD 65536 < 65536 /\ y MOD 65536 < 65536` by simp[]) >>
  (`x MOD 65536 * F' <= 65535 * 255 /\ y MOD 65536 * F' <= 65535 * 255` by (conj_tac >> irule LESS_MONO_MULT2 >> decide_tac)) >>
  (qpat_x_assum `x MOD 65536 * F' <= _` mp_tac >> qpat_x_assum `y MOD 65536 * F' <= _` mp_tac >> rpt (pop_assum kall_tac)) >>
  (qspec_tac (`x MOD 65536 * F'`, `P`) >> qspec_tac (`y MOD 65536 * F'`, `Q`)) >>
  (rpt strip_tac >> intLib.ARITH_TAC));

val asr8b = prove(``F' < 256 ==>
   (i2w ((&(x MOD 65536) - &(y MOD 65536)) * &F') : word32) >> 8 = i2w (((&(x MOD 65536) - &(y MOD 65536)) * &F') / 256)``, (strip_tac >> irule asr8 >> irule asr_bnd >> first_assum ACCEPT_TAC));
val sh16 = prove(``w2n ((16w:word32) && 31w) = 16 /\ w2n ((8w:word32) && 31w) = 8``, EVAL_TAC);
val conic_run = prove(``srcbuf env m src /\ th.regs 55 = n2w a /\ th.regs 56 = n2w b /\ th.regs 57 = n2w c /\ th.regs 59 = n2w toff /\
   th.regs 60 = n2w tn /\ th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ a < 32768 /\ b < 32768 /\ c < 65536 /\
   px < 2048 /\ py < 2048 /\ tn <= 256 /\ toff + tn + 1 <= LENGTH src ==>
   ?r'. bexec rk_conic env th m = (th with regs := r', m) /\ r' 61 = n2w (grad_t src 3 a b c d toff tn px py) /\
        !r. r < 61 \/ 79 <= r ==> r' r = th.regs r``,
  (strip_tac) >>
  (qabbrev_tac `EX = &(16 * px + 8) - &a : int` >> qabbrev_tac `EY = &(16 * py + 8) - &b : int`) >>
  (`ABS EX <= 32767 /\ ABS EY <= 32767` by (qunabbrev_tac `EX` >> qunabbrev_tac `EY` >> rpt (qpat_x_assum `Abbrev _` kall_tac) >> intLib.ARITH_TAC)) >>
  (`(n2w (16 * px + 8) - n2w a : word32) = i2w EX /\ (n2w (16 * py + 8) - n2w b : word32) = i2w EY` by
     (qunabbrev_tac `EX` >> qunabbrev_tac `EY` >> rewrite_tac[i2w_num, i2w_sub])) >>
  (qabbrev_tac `AX = Num (ABS EX)` >> qabbrev_tac `AY = Num (ABS EY)`) >>
  (`AX <= 32767 /\ AY <= 32767 /\ AX < 2147483648 /\ AY < 2147483648` by (simp[Abbr `AX`, Abbr `AY`] >> imp_res_tac abs_le >> simp[])) >>
  (qabbrev_tac `U = if AX + AY = 0 then 0 else (AY * 65536) DIV (AX + AY)`) >>
  (`U <= 65536` by simp[Abbr `U`, u_le]) >>
  (`tn < 4294967296` by (qpat_x_assum `tn <= 256` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac)) >>
  (qspecl_then [`U`, `tn`] mp_tac (Q.GENL [`U`, `tn`] jf_w) >> impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  (qabbrev_tac `J = (U * tn) DIV 65536` >> qabbrev_tac `FR = ((U * tn) DIV 256) MOD 256`) >>
  (`toff + J < LENGTH src /\ (J <> tn ==> toff + J + 1 < LENGTH src)` by (rpt (qpat_x_assum `Abbrev _` kall_tac) >> intLib.ARITH_TAC)) >>
  (`LENGTH src < 4294967296` by fs[srcbuf_def]) >>
  (`toff + J < 4294967296 /\ J < 4294967296` by (rpt (qpat_x_assum `Abbrev _` kall_tac) >> intLib.ARITH_TAC)) >>
  (qspecl_then [`env`, `m`, `src`, `toff + J`] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  (`J <> tn ==> !th. resolve env th (Buf 2) (w2n (n2w (toff + J + 1) : word32)) = SOME (G (EL 2 env.handles) (toff + J + 1))` by
     (strip_tac >> qspecl_then [`env`, `m`, `src`, `toff + J + 1`] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- fs[] >> simp[])) >>
  (`J <> tn ==> m (G (EL 2 env.handles) (toff + J + 1)) = EL (toff + J + 1) src` by
     (strip_tac >> qspecl_then [`env`, `m`, `src`, `toff + J + 1`] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- fs[] >> simp[])) >>
  (qspecl_then [`AX`, `AY`] mp_tac (Q.GENL [`AX`, `AY`] u_w) >> impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  (`((n2w J : word32) = n2w tn) <=> J = tn` by (rpt (qpat_x_assum `Abbrev _` kall_tac) >> simp[wordsTheory.n2w_11])) >>
  (`FR < 256` by simp[Abbr `FR`]) >>
  (qspec_then `EX` mp_tac (Q.GEN `E` sgn_w) >> impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  (qspec_then `EY` mp_tac (Q.GEN `E` sgn_w) >> impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  (rewrite_tac[rk_conic_def]) >>
  (`udiv (n2w (AY * 65536)) (n2w (AX + AY) + b2w (AX + AY = 0) : word32) = n2w U` by (qpat_x_assum `Abbrev (U = _)` (fn t => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] t]) >> irule u_w2 >> asm_rewrite_tac[])) >>
  (`udiv (n2w (AY * 65536)) (n2w (AX + AY) + b2w (AX = 0 /\ AY = 0) : word32) = n2w U` by
     (`(AX = 0 /\ AY = 0) = (AX + AY = 0)` by decide_tac >> pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC)) >>
  (Cases_on `0 <= EX` >> Cases_on `0 <= EY` >> Cases_on `J = tn` >>
  full_simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: combinTheory.APPLY_UPDATE_THM :: LET_THM :: pairTheory.UNCURRY_DEF ::
     b2w_ne :: sh16 :: add_w :: abs_pos :: abs_neg :: nn_w :: and16 :: GSYM integerTheory.INT_NOT_LE :: []) >>
  simp_tac (kss ++ boolSimps.UNWIND_ss) [gpuMachineTheory.thread_component_equality, combinTheory.APPLY_UPDATE_THM] >>
  rpt conj_tac >> TRY (qx_gen_tac `r` >> strip_tac >> rw[] >> fs[] >> NO_TAC) >>
  TRY (rewrite_tac[i2w_num] >> rewrite_tac[i2w_sub, integer_wordTheory.word_i2w_add, integer_wordTheory.word_i2w_mul] >>
       asm_simp_tac std_ss [asr8b] >> rewrite_tac[i2w_sub, integer_wordTheory.word_i2w_add] >> rewrite_tac[w2n_mod16] >>
       AP_TERM_TAC >> AP_TERM_TAC) >>
  TRY (qunabbrev_tac `FR`) >> TRY (qunabbrev_tac `J`) >> TRY (qunabbrev_tac `U`) >> TRY (qunabbrev_tac `AX`) >>
  TRY (qunabbrev_tac `AY`) >> TRY (qunabbrev_tac `EX`) >> TRY (qunabbrev_tac `EY`) >>
  rpt (qpat_x_assum `Abbrev _` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  asm_simp_tac std_ss [grad_t_def, LET_THM, turn_def, GSYM integerTheory.INT_NOT_LE, ADD_ASSOC] >>
  rewrite_tac[GSYM integerTheory.INT_ADD]));

Theorem divchain = divchain;
Theorem sqchain = sqchain;
Theorem sqseq = sqseq;
Theorem linear_run = linear_run;
Theorem radial_run = radial_run;
Theorem conic_run = conic_run;
Theorem udiv_n2w = udiv_n2w;
Theorem root_le = root_le;
Theorem root_small = root_small;
Theorem fun16 = fun16;
Theorem i2w_sub = i2w_sub;
Theorem prod_bound = prod_bound;
Theorem in_range = in_range;
Theorem wlt = wlt;
Theorem int_rng = int_rng;
Theorem ls_w = ls_w;
Theorem lo_w = lo_w;
Theorem sub_w = sub_w;
Theorem add_w = add_w;
Theorem mul_w = mul_w;
Theorem A1 = A1;
Theorem and16 = and16;
Theorem and255 = and255;
Theorem load_src = load_src;
Theorem with_same = with_same;
Theorem mask_i2w = mask_i2w;
Theorem w2n_mod16 = w2n_mod16;
Theorem i2w_num = i2w_num;
fun tryprove (lbl:string) tm tac = prove(tm, tac);
fun stepsthm (lbl:string) tm tacs = prove(tm, List.foldl (fn (t, acc) => acc >> t) ALL_TAC tacs);
val b2w_ne = prove(``!p. (b2w p <> (0w:word32)) = p``, rw[b2w_def]);
val chan_w = prove(``((x:word32) >>> (8 * i)) && 255w = n2w (chan x i)``, (rewrite_tac[A1, and255, chan_def] >> simp[] >>
   `w2n (x:word32) DIV 2 ** (8 * i) < 4294967296` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n x` >>
      simp[DIV_LESS_EQ] >> mp_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> simp[]) >> simp[]));
val chan_ws = map (fn i => SIMP_RULE std_ss [] (Q.INST [`i` |-> i] chan_w)) [`0`, `1`, `2`, `3`];
val chan_lt = prove(``chan x i < 256``, (simp[chan_def]));
val sa_w = prove(``(x:word32) >>> 24 = n2w (chan x 3)``, (rewrite_tac[A1, chan_def] >> simp[] >> `w2n (x:word32) < 4294967296` by (mp_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> simp[]) >>
   `w2n x DIV 16777216 < 256` by simp[DIV_LT_X] >> simp[]));
val pack4w = blastLib.BBLAST_PROVE ``(a:word32) <+ 256w /\ b <+ 256w /\ c <+ 256w /\ d <+ 256w ==>
   ((a || b << 8) || (c << 16 || d << 24)) = a + b * 256w + c * 65536w + d * 16777216w``;
val pack4 = prove(``(a:num) < 256 /\ (b:num) < 256 /\ (c:num) < 256 /\ (d:num) < 256 ==>
   (((n2w a || n2w b << 8) || (n2w c << 16 || n2w d << 24)) : word32) = n2w (a + 256 * b + 65536 * c + 16777216 * d)``, (strip_tac >> mp_tac (INST [``a:word32`` |-> ``n2w a : word32``, ``b:word32`` |-> ``n2w b : word32``, ``c:word32`` |-> ``n2w c : word32``, ``d:word32`` |-> ``n2w d : word32``] pack4w) >> (impl_tac >- simp[lo_w]) >> disch_then SUBST1_TAC >>
   simp[wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w]));
fun clamp_tm x = ``Seq (Set 49 (Bin UShr (Reg ^x) (Const 24w)))
        (Seq (Seq (Set 46 (Bin IAnd (Bin UShr (Reg ^x) (Const 0w)) (Const 255w))) (If (Bin ULt (Reg 49) (Reg 46)) (Set 46 (Reg 49)) Skip))
          (Seq (Seq (Set 47 (Bin IAnd (Bin UShr (Reg ^x) (Const 8w)) (Const 255w))) (If (Bin ULt (Reg 49) (Reg 47)) (Set 47 (Reg 49)) Skip))
            (Seq (Seq (Set 48 (Bin IAnd (Bin UShr (Reg ^x) (Const 16w)) (Const 255w))) (If (Bin ULt (Reg 49) (Reg 48)) (Set 48 (Reg 49)) Skip))
              (Set ^x (Bin IOr (Bin IOr (Reg 46) (Bin IShl (Reg 47) (Const 8w))) (Bin IOr (Bin IShl (Reg 48) (Const 16w)) (Bin IShl (Reg 49) (Const 24w))))))))``;
val CL = clamp_tm ``x:num``;
val clamp_run = prove(``x <> 46 /\ x <> 47 /\ x <> 48 /\ x <> 49 ==>
   ?r'. bexec ^CL env th m = (th with regs := r', m) /\ r' x = clamp (th.regs x) /\
        !r. r <> x /\ r <> 46 /\ r <> 47 /\ r <> 48 /\ r <> 49 ==> r' r = th.regs r``, (strip_tac >> `46 <> x /\ 47 <> x /\ 48 <> x /\ 49 <> x` by decide_tac >> qabbrev_tac `c = th.regs x` >>
   `chan c 0 < 256 /\ chan c 1 < 256 /\ chan c 2 < 256 /\ chan c 3 < 256` by simp[chan_lt] >>
   `chan c 0 < 4294967296 /\ chan c 1 < 4294967296 /\ chan c 2 < 4294967296 /\ chan c 3 < 4294967296` by decide_tac >>
   simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: combinTheory.APPLY_UPDATE_THM :: LET_THM :: pairTheory.UNCURRY_DEF :: []) >>
   CONV_TAC evc >> asm_simp_tac kss (combinTheory.APPLY_UPDATE_THM :: sa_w :: chan_ws) >>
   asm_simp_tac kss [lo_w, b2w_ne, combinTheory.APPLY_UPDATE_THM] >>
   Cases_on `chan c 3 < chan c 0` >> Cases_on `chan c 3 < chan c 1` >> Cases_on `chan c 3 < chan c 2` >>
   asm_simp_tac kss (lo_w :: b2w_ne :: combinTheory.APPLY_UPDATE_THM :: pairTheory.UNCURRY_DEF :: LET_THM :: sa_w :: chan_ws) >>
   asm_simp_tac kss (lo_w :: b2w_ne :: combinTheory.APPLY_UPDATE_THM :: pairTheory.UNCURRY_DEF :: LET_THM :: sa_w :: chan_ws) >>
   simp_tac (kss ++ boolSimps.UNWIND_ss) [gpuMachineTheory.thread_component_equality, combinTheory.APPLY_UPDATE_THM] >>
   asm_simp_tac kss [pack4] >>
   rpt conj_tac >> TRY (qx_gen_tac `r` >> strip_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
   simp_tac std_ss [clamp_def, MIN_DEF] >> AP_TERM_TAC >> rw[] >> decide_tac));
val LERP = ``(Set 0 (Bin IOr (Bin IOr (Bin IShl (Bin UShr (Bin IAdd (Bin IAdd (Bin IMul (Bin IAnd (Bin UShr (Reg 82) (Const 0w)) (Const 255w)) (Bin ISub (Const 256w) (Reg 84))) (Bin IMul (Bin IAnd (Bin UShr (Reg 83) (Const 0w)) (Const 255w)) (Reg 84))) (Const 128w)) (Const 8w)) (Const 0w)) (Bin IShl (Bin UShr (Bin IAdd (Bin IAdd (Bin IMul (Bin IAnd (Bin UShr (Reg 82) (Const 8w)) (Const 255w)) (Bin ISub (Const 256w) (Reg 84))) (Bin IMul (Bin IAnd (Bin UShr (Reg 83) (Const 8w)) (Const 255w)) (Reg 84))) (Const 128w)) (Const 8w)) (Const 8w))) (Bin IOr (Bin IShl (Bin UShr (Bin IAdd (Bin IAdd (Bin IMul (Bin IAnd (Bin UShr (Reg 82) (Const 16w)) (Const 255w)) (Bin ISub (Const 256w) (Reg 84))) (Bin IMul (Bin IAnd (Bin UShr (Reg 83) (Const 16w)) (Const 255w)) (Reg 84))) (Const 128w)) (Const 8w)) (Const 16w)) (Bin IShl (Bin UShr (Bin IAdd (Bin IAdd (Bin IMul (Bin IAnd (Bin UShr (Reg 82) (Const 24w)) (Const 255w)) (Bin ISub (Const 256w) (Reg 84))) (Bin IMul (Bin IAnd (Bin UShr (Reg 83) (Const 24w)) (Const 255w)) (Reg 84))) (Const 128w)) (Const 8w)) (Const 24w)))))``;
val mix_lt = prove(``(a:num) < 256 /\ (b:num) < 256 /\ w <= 256 ==> (a * (256 - w) + b * w + 128) DIV 256 < 256``, (strip_tac >> `a * (256 - w) <= 255 * (256 - w) /\ b * w <= 255 * w` by (conj_tac >> irule LESS_MONO_MULT >> decide_tac) >>
   `a * (256 - w) + b * w + 128 < 256 * 256` by (qpat_x_assum `a * _ <= _` mp_tac >> qpat_x_assum `b * _ <= _` mp_tac >>
      qpat_x_assum `w <= 256` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`a * (256 - w)`, `P`) >> qspec_tac (`b * w`, `Q`) >>
      rpt strip_tac >> intLib.ARITH_TAC) >>
   simp[DIV_LT_X]));
val lerp_run = prove(``th.regs 82 = ca /\ th.regs 83 = cb /\ th.regs 84 = n2w w /\ w <= 256 ==>
   bexec ^LERP env th m = (th with regs := (0 =+ lerp ca cb w) th.regs, m)``, (strip_tac >>
   `!i. i < 4 ==> chan ca i < 256 /\ chan cb i < 256` by simp[chan_lt] >>
   `!a b. a < 256 /\ b < 256 ==> a * (256 - w) + b * w + 128 < 4294967296` by
      (rpt strip_tac >> `(a * (256 - w) + b * w + 128) DIV 256 < 256` by (irule mix_lt >> simp[]) >> fs[DIV_LT_X]) >>
   simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: []) >> CONV_TAC evc >>
   asm_simp_tac kss (wordsTheory.SHIFT_ZERO :: chan_ws) >>
   `(256w : word32) - n2w w = n2w (256 - w)` by (`(256w:word32) = n2w 256` by EVAL_TAC >> pop_assum SUBST1_TAC >> irule sub_w >> decide_tac) >>
   asm_simp_tac kss [mul_w, add_w] >>
   `!i. i < 4 ==> chan ca i * (256 - w) + chan cb i * w + 128 < 4294967296` by (rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
   asm_simp_tac kss [A1] >> simp_tac kss [wordsTheory.w2n_n2w, wordsTheory.dimword_32] >>
   `!i. i < 4 ==> (chan ca i * (256 - w) + chan cb i * w + 128) MOD 4294967296 = chan ca i * (256 - w) + chan cb i * w + 128` by
      (rpt strip_tac >> irule LESS_MOD >> res_tac) >>
   `!i. i < 4 ==> (chan ca i * (256 - w) + chan cb i * w + 128) DIV 256 < 256` by (rpt strip_tac >> irule mix_lt >> simp[chan_lt]) >>
   asm_simp_tac std_ss [] >> asm_simp_tac std_ss [pack4] >> simp[lerp_def, LET_THM]));
val clampregs_def = Define `clampregs x (r : num -> word32) =
  (x =+ clamp (r x)) ((48 =+ n2w (MIN (chan (r x) 2) (chan (r x) 3))) ((47 =+ n2w (MIN (chan (r x) 1) (chan (r x) 3)))
    ((46 =+ n2w (MIN (chan (r x) 0) (chan (r x) 3))) ((49 =+ n2w (chan (r x) 3)) r))))`;
val clamp_exact = prove(``x <> 46 /\ x <> 47 /\ x <> 48 /\ x <> 49 ==>
   bexec ^CL env th m = (th with regs := clampregs x th.regs, m)``, (strip_tac >> `46 <> x /\ 47 <> x /\ 48 <> x /\ 49 <> x` by decide_tac >> qabbrev_tac `c = th.regs x` >>
   `chan c 0 < 256 /\ chan c 1 < 256 /\ chan c 2 < 256 /\ chan c 3 < 256` by simp[chan_lt] >>
   `chan c 0 < 4294967296 /\ chan c 1 < 4294967296 /\ chan c 2 < 4294967296 /\ chan c 3 < 4294967296` by decide_tac >>
   simp_tac kss (bexec_def :: eval_def :: binop_def :: setreg_def :: combinTheory.APPLY_UPDATE_THM :: LET_THM :: pairTheory.UNCURRY_DEF :: []) >>
   CONV_TAC evc >> asm_simp_tac kss (combinTheory.APPLY_UPDATE_THM :: sa_w :: chan_ws) >>
   asm_simp_tac kss [lo_w, b2w_ne, combinTheory.APPLY_UPDATE_THM] >>
   Cases_on `chan c 3 < chan c 0` >> Cases_on `chan c 3 < chan c 1` >> Cases_on `chan c 3 < chan c 2` >>
   asm_simp_tac kss (lo_w :: b2w_ne :: combinTheory.APPLY_UPDATE_THM :: pairTheory.UNCURRY_DEF :: LET_THM :: sa_w :: chan_ws) >>
   asm_simp_tac kss (lo_w :: b2w_ne :: combinTheory.APPLY_UPDATE_THM :: pairTheory.UNCURRY_DEF :: LET_THM :: sa_w :: chan_ws) >>
   asm_simp_tac kss [pack4, gpuMachineTheory.thread_component_equality, FUN_EQ_THM, clampregs_def] >>
   rw[combinTheory.APPLY_UPDATE_THM, clamp_def, MIN_DEF] >> fs[] >> AP_TERM_TAC >> rw[] >> decide_tac));
val lerp_exact = prove(``w2n (th.regs 84) <= 256 ==>
   bexec rk_lerp env th m = (th with regs := (0 =+ lerp (th.regs 82) (th.regs 83) (w2n (th.regs 84))) th.regs, m)``, (strip_tac >> rewrite_tac[rk_lerp_def] >> irule lerp_run >> simp[]));
val spos_le = prove(``spos src off j <= 65536 /\ spos src off j < 4294967296``, (simp[spos_def, turn_def]));
val wmin = prove(``!e:word32. n2w (MIN (w2n e) 65536) = if 65536w <+ e then 65536w else e``, (Cases >> simp[wordsTheory.word_lo_n2w] >> rw[MIN_DEF] >> fs[] >> `n = 65536` by decide_tac >> simp[]));
fun stop_ex lbl tm ix idef = tryprove lbl tm
  (strip_tac >> `LENGTH src < 4294967296` by fs[srcbuf_def] >>
   qspecl_then [`env`, `m`, `src`, ix] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- simp[] >> strip_tac >>
   simp_tac kss [idef, bexec_def, eval_def, binop_def, setreg_def, LET_THM, pairTheory.UNCURRY_DEF] >>
   asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, b2w_ne, wordsTheory.word_add_n2w, wordsTheory.word_mul_n2w] >>
   rewrite_tac[spos_def, turn_def, wmin] >>
   Cases_on `65536w <+ EL (^(Parse.Term ix)) src` >>
   asm_simp_tac kss [gpuMachineTheory.thread_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[]);
val stopa_exact = stop_ex "STOPA" ``srcbuf env m src /\ th.regs 53 = n2w off /\ th.regs 79 = n2w k /\ off + 2 * k < LENGTH src ==>
   bexec rk_stopa env th m = (th with regs := (80 =+ n2w (spos src off k)) th.regs, m)`` `off + 2 * k : num` rk_stopa_def;
val stopb_exact = stop_ex "STOPB" ``srcbuf env m src /\ th.regs 53 = n2w off /\ th.regs 79 = n2w k /\ off + 2 * (k + 1) < LENGTH src ==>
   bexec rk_stopb env th m = (th with regs := (81 =+ n2w (spos src off (k + 1))) th.regs, m)`` `off + 2 * (k + 1) : num` rk_stopb_def;
val clampca_exact = prove(``bexec rk_clampca env th m = (th with regs := clampregs 82 th.regs, m)``, (rewrite_tac[rk_clampca_def] >> irule clamp_exact >> simp[]));
val clampcb_exact = prove(``bexec rk_clampcb env th m = (th with regs := clampregs 83 th.regs, m)``, (rewrite_tac[rk_clampcb_def] >> irule clamp_exact >> simp[]));
val clampcol_exact = prove(``bexec rk_clampcol env th m = (th with regs := clampregs 0 th.regs, m)``, (rewrite_tac[rk_clampcol_def] >> irule clamp_exact >> simp[]));
val SS = ``srcbuf env m src /\ th.regs 53 = n2w off /\ th.regs 54 = n2w n /\ th.regs 61 = n2w t /\ th.regs 79 = n2w k /\
   t <= 65536 /\ n <= 256 /\ k < 256 /\ off + 2 * n <= LENGTH src ==>
   ?r'. bexec rk_stopstep env th m = (th with regs := r', m) /\
        r' 0 = (if k + 1 < n then sstep src off t (th.regs 0) k else th.regs 0) /\
        !r. r <> 0 /\ ~(46 <= r /\ r <= 49) /\ ~(80 <= r /\ r <= 84) ==> r' r = th.regs r``;
val FIN = (asm_simp_tac kss [setreg_def, combinTheory.APPLY_UPDATE_THM, clampca_exact, clampcb_exact, pairTheory.UNCURRY_DEF, LET_THM, ls_w, spos_le]) >>
  (TRY (`spos src off k <= spos src off (k + 1)` by decide_tac)) >>
  (asm_simp_tac kss [setreg_def, combinTheory.APPLY_UPDATE_THM, clampca_exact, clampcb_exact, pairTheory.UNCURRY_DEF, LET_THM, ls_w, spos_le,
        lerp_exact, clampregs_def]) >>
  (simp_tac (kss ++ boolSimps.UNWIND_ss) [gpuMachineTheory.thread_component_equality, combinTheory.APPLY_UPDATE_THM, clampregs_def]) >>
  (rpt strip_tac >> rw[combinTheory.APPLY_UPDATE_THM] >> fs[]);
val stopstep_run = stepsthm "STOPSTEP" SS [
  strip_tac >> `LENGTH src < 4294967296` by fs[srcbuf_def],
  `((n2w k + 1w : word32) <+ n2w n) <=> k + 1 < n` by simp[wordsTheory.word_add_n2w, wordsTheory.word_lo_n2w],
  Cases_on `k + 1 < n` >| [ALL_TAC,
     asm_simp_tac kss [rk_stopstep_def, bexec_def, eval_def, binop_def, b2w_ne] >> qexists_tac `th.regs` >> simp[with_same]],
  `off + 2 * k < LENGTH src /\ off + 2 * (k + 1) < LENGTH src /\ off + 2 * k + 1 < LENGTH src /\ off + 2 * k + 3 < LENGTH src` by decide_tac,
  qspecl_then [`env`, `m`, `src`, `off + 2 * k + 1`] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- simp[] >> strip_tac,
  qspecl_then [`env`, `m`, `src`, `off + 2 * k + 3`] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- simp[] >> strip_tac,
  `(n2w off + (2w * n2w k + 1w) : word32) = n2w (off + 2 * k + 1) /\ (n2w off + (2w * n2w k + 3w) : word32) = n2w (off + 2 * k + 3)`
     by simp[wordsTheory.word_add_n2w, wordsTheory.word_mul_n2w],
  `t < 4294967296` by decide_tac,
  asm_simp_tac kss [sstep_def, LET_THM],
  `!A. A <= t ==> ((n2w t - n2w A : word32) << w2n (8w && 31w : word32)) = n2w ((t - A) * 256)` by
     (rpt strip_tac >> `w2n (8w && 31w : word32) = 8` by EVAL_TAC >> asm_rewrite_tac[] >>
      `(n2w t - n2w A : word32) = n2w (t - A)` by (irule sub_w >> decide_tac) >> asm_rewrite_tac[wordsTheory.word_lsl_n2w] >> simp[]),
  `!A B. A <= t /\ ~(B <= t) /\ B <= 65536 ==> udiv (n2w ((t - A) * 256)) (n2w B - n2w A : word32) = n2w (((t - A) * 256) DIV (B - A)) /\
       w2n (n2w (((t - A) * 256) DIV (B - A)) : word32) = ((t - A) * 256) DIV (B - A) /\ ((t - A) * 256) DIV (B - A) <= 256` by
     (rpt gen_tac >> strip_tac >> `((t - A) * 256) DIV (B - A) < 256` by (simp[DIV_LT_X] >> decide_tac) >>
      `(t - A) * 256 < 4294967296 /\ B < 4294967296 /\ 0 < B - A` by decide_tac >>
      `(n2w B - n2w A : word32) = n2w (B - A)` by (irule sub_w >> decide_tac) >> asm_rewrite_tac[] >>
      rpt conj_tac >- (irule udiv_n2w >> decide_tac) >- (rewrite_tac[wordsTheory.w2n_n2w, wordsTheory.dimword_32] >> irule LESS_MOD >> decide_tac) >>
      decide_tac),
  rewrite_tac[rk_stopstep_def] >> asm_simp_tac kss [bexec_def, eval_def, binop_def, b2w_ne, LET_THM],
  qspecl_then [`env`, `m`, `src`, `th`, `off`, `k`] mp_tac (Q.GENL [`env`, `m`, `src`, `th`, `off`, `k`] stopa_exact) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then (fn t => rewrite_tac [t]),
  simp_tac kss [pairTheory.UNCURRY_DEF],
  qspecl_then [`env`, `m`, `src`, `th with regs := (80 =+ n2w (spos src off k)) th.regs`, `off`, `k`] mp_tac
     (Q.GENL [`env`, `m`, `src`, `th`, `off`, `k`] stopb_exact) >>
     impl_tac >- asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >> disch_then (fn t => rewrite_tac [t]),
  simp_tac kss [pairTheory.UNCURRY_DEF, combinTheory.APPLY_UPDATE_THM] >> asm_simp_tac kss [ls_w, spos_le],
  `spos src off k <= 65536 /\ spos src off (k + 1) <= 65536` by simp[spos_le],
  Cases_on `spos src off (k + 1) <= t` >> Cases_on `spos src off k <= t`,
  FIN, FIN, FIN, FIN];
val SG = ``\c j. if j + 1 < n then sstep src off t c j else c``;
val fold_on = prove(``!l c. EVERY (\j. j + 1 < n) l ==> FOLDL ^SG c l = FOLDL (sstep src off t) c l``, (Induct >> simp[]));
val fold_off = prove(``!l c. EVERY (\j. ~(j + 1 < n)) l ==> FOLDL ^SG c l = c``, (Induct >> simp[]));
val fold_all = prove(``0 < n /\ n <= 256 ==>
   FOLDL ^SG c (GENLIST (\j. 0 + j) 255) = FOLDL (sstep src off t) c (COUNT_LIST (n - 1))``, (strip_tac >> `(\j:num. 0 + j) = I` by simp[FUN_EQ_THM] >> pop_assum SUBST1_TAC >>
   `255 = (256 - n) + (n - 1)` by decide_tac >> pop_assum (fn t => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [t]))) >>
   rewrite_tac[listTheory.GENLIST_APPEND, rich_listTheory.FOLDL_APPEND, rich_listTheory.COUNT_LIST_GENLIST] >>
   `EVERY (\j. j + 1 < n) (GENLIST I (n - 1))` by simp[listTheory.EVERY_GENLIST] >>
   `EVERY (\j. ~(j + 1 < n)) (GENLIST (\t. I (t + (n - 1))) (256 - n))` by simp[listTheory.EVERY_GENLIST] >>
   simp[fold_on, fold_off]));
val stopstep_g = Q.GENL [`th`, `k`] stopstep_run;
val stops_loop = prove(``!K i th. srcbuf env m src /\ th.regs 53 = n2w off /\ th.regs 54 = n2w n /\ th.regs 61 = n2w t /\
   t <= 65536 /\ n <= 256 /\ i + K <= 256 /\ off + 2 * n <= LENGTH src ==>
   ?r'. liter 79 (\(th, m). bexec rk_stopstep env th m) K i (th, m) = (th with regs := r', m) /\
        r' 0 = FOLDL ^SG (th.regs 0) (GENLIST (\j. i + j) K) /\
        !r. r <> 0 /\ r <> 79 /\ ~(46 <= r /\ r <= 49) /\ ~(80 <= r /\ r <= 84) ==> r' r = th.regs r``, (Induct >- (rw[liter_def] >> qexists_tac `th.regs` >> simp[with_same]) >>
   rpt gen_tac >> strip_tac >> rewrite_tac[liter_def, listTheory.GENLIST_CONS, listTheory.FOLDL] >> simp_tac std_ss [] >>
   qabbrev_tac `th1 = setreg 79 (n2w i) th` >>
   qspecl_then [`th1`, `i`] mp_tac stopstep_g >>
   (impl_tac >- (simp[Abbr `th1`, setreg_def, combinTheory.APPLY_UPDATE_THM] >> decide_tac)) >> strip_tac >> asm_rewrite_tac[] >>
   first_x_assum (qspecl_then [`i + 1`, `th1 with regs := r'`] mp_tac) >>
   (impl_tac >- (fs[Abbr `th1`, setreg_def, combinTheory.APPLY_UPDATE_THM])) >> strip_tac >>
   `(\j. i + j) o SUC = (\j. i + 1 + j)` by simp[FUN_EQ_THM] >>
   qexists_tac `r''` >> fs[Abbr `th1`, setreg_def, combinTheory.APPLY_UPDATE_THM] >>
   rpt strip_tac >> fs[]));
val stops_g = stops_loop;
val stops_run = stepsthm "STOPS_RUN" ``srcbuf env m src /\ th.regs 53 = n2w off /\ th.regs 54 = n2w n /\ th.regs 61 = n2w t /\
   t <= 65536 /\ 0 < n /\ n <= 256 /\ off + 2 * n <= LENGTH src /\ bound env 1 = 255 ==>
   ?r'. bexec rk_stops env th m = (th with regs := r', m) /\ r' 0 = stops src off n t /\
        !r. r <> 0 /\ r <> 79 /\ ~(46 <= r /\ r <= 49) /\ ~(80 <= r /\ r <= 84) ==> r' r = th.regs r`` [
  strip_tac >> `LENGTH src < 4294967296` by fs[srcbuf_def],
  qspecl_then [`env`, `m`, `src`, `off + 1`] mp_tac (Q.GENL [`env`, `m`, `src`, `j`] load_src) >> impl_tac >- simp[] >> strip_tac,
  `(n2w off + 1w : word32) = n2w (off + 1)` by simp[wordsTheory.word_add_n2w],
  rewrite_tac[rk_stops_def] >> asm_simp_tac kss [bexec_def, eval_def, binop_def, LET_THM, pairTheory.UNCURRY_DEF, setreg_def, clampcol_exact],
  qmatch_goalsub_abbrev_tac `liter 79 _ 255 0 (TH, m)`,
  qspecl_then [`255`, `0`, `TH`] mp_tac stops_g >>
     (impl_tac >- (simp[Abbr `TH`, clampregs_def, combinTheory.APPLY_UPDATE_THM] >> decide_tac)) >> strip_tac,
  `TH with regs := r' = th with regs := r'` by simp[Abbr `TH`, gpuMachineTheory.thread_component_equality],
  qexists_tac `r'` >> conj_tac >- asm_rewrite_tac[],
  conj_tac >- (`TH.regs 0 = clamp (EL (off + 1) src)` by simp[Abbr `TH`, clampregs_def, combinTheory.APPLY_UPDATE_THM] >>
     asm_rewrite_tac[stops_def] >> irule fold_all >> asm_rewrite_tac[]),
  rpt strip_tac >> `r' r = TH.regs r` by (first_x_assum irule >> asm_rewrite_tac[]) >> asm_rewrite_tac[] >>
     `0 <> r /\ 46 <> r /\ 47 <> r /\ 48 <> r /\ 49 <> r` by decide_tac >>
     qunabbrev_tac `TH` >> simp_tac kss [clampregs_def] >> asm_rewrite_tac [combinTheory.APPLY_UPDATE_THM]];
val ndiv_le = prove(``!r c. r < c ==> (r * 65536) DIV c <= 65536``, (rpt strip_tac >> irule LESS_EQ_TRANS >> qexists_tac `(65536 * c) DIV c` >> conj_tac
   >- (irule DIV_LE_MONOTONE >> simp[]) >> simp[MULT_DIV]));
val idiv_le = prove(``!N D:int. ~(N <= 0) /\ ~(D <= N) ==> Num ((N * 65536) / D) <= 65536``, (rpt strip_tac >>
   qspec_then `N` mp_tac integerTheory.NUM_POSINT_EXISTS >> (impl_tac >- intLib.ARITH_TAC) >> strip_tac >>
   qspec_then `D` mp_tac integerTheory.NUM_POSINT_EXISTS >> (impl_tac >- intLib.ARITH_TAC) >> strip_tac >>
   rpt BasicProvers.VAR_EQ_TAC >> fs[] >>
   `(&n * 65536 : int) = &(n * 65536)` by simp[integerTheory.INT_MUL] >> pop_assum SUBST1_TAC >>
   `n' <> 0` by decide_tac >> simp[integerTheory.INT_DIV] >>
   qspecl_then [`n`, `n'`] mp_tac ndiv_le >> (impl_tac >- decide_tac) >> simp[]));
val nmod_le = prove(``Num ((x:int) % 65536) <= 65536``, (qspecl_then [`x`, `65536`] mp_tac integerTheory.INT_MOD_BOUNDS >> simp[] >> strip_tac >>
   qspec_then `x % 65536` mp_tac integerTheory.NUM_POSINT_EXISTS >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
   fs[]));
val grad_le = prove(``(kind = 1 \/ kind = 2 \/ kind = 3) ==> grad_t src kind a b c d toff tn px py <= 65536``, (strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp_tac std_ss [grad_t_def, LET_THM, turn_def] >>
   TRY (MATCH_ACCEPT_TAC nmod_le) >>
   rpt IF_CASES_TAC >> TRY (irule idiv_le >> asm_rewrite_tac[] >> NO_TAC) >> TRY (irule ndiv_le >> decide_tac >> NO_TAC) >> simp[]));
val lin_t = prove(``th.regs 55 = n2w a /\ th.regs 56 = n2w b /\ th.regs 57 = n2w c /\ th.regs 58 = n2w d /\
   th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ a < 32768 /\ b < 32768 /\ c < 32768 /\ d < 32768 /\
   px < 2048 /\ py < 2048 ==>
   ?r'. bexec rk_linear env th m = (th with regs := r', m) /\ r' 61 = n2w (grad_t src 1 a b c d toff tn px py) /\
        !r. r <> 2 /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r``, (strip_tac >> qspecl_then [`a`, `b`, `c`, `d`, `16 * px + 8`, `16 * py + 8`] mp_tac
     (Q.GENL [`a`, `b`, `c`, `d`, `x`, `y`] linear_run) >> (impl_tac >- (asm_rewrite_tac[] >> decide_tac)) >> strip_tac >>
   qexists_tac `r'` >> asm_rewrite_tac[] >> conj_tac >- simp_tac std_ss [grad_t_def, LET_THM, turn_def] >>
   rpt strip_tac >> first_x_assum irule >> decide_tac));
val rad_t = prove(``th.regs 55 = n2w a /\ th.regs 56 = n2w b /\ th.regs 57 = n2w c /\
   th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ a < 32768 /\ b < 32768 /\ 0 < c /\ c < 32768 /\
   px < 2048 /\ py < 2048 ==>
   ?r'. bexec rk_radial env th m = (th with regs := r', m) /\ r' 61 = n2w (grad_t src 2 a b c d toff tn px py) /\
        !r. r <> 2 /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r``, (strip_tac >> qspecl_then [`a`, `b`, `c`, `16 * px + 8`, `16 * py + 8`] mp_tac
     (Q.GENL [`a`, `b`, `c`, `x`, `y`] radial_run) >> (impl_tac >- (asm_rewrite_tac[] >> decide_tac)) >> strip_tac >>
   qexists_tac `r'` >> asm_rewrite_tac[] >> conj_tac >- simp_tac std_ss [grad_t_def, LET_THM, turn_def] >>
   rpt strip_tac >> first_x_assum irule >> decide_tac));
val bexec_seq = prove(``bexec (Seq s1 s2) env th m = (let (th1, m1) = bexec s1 env th m in bexec s2 env th1 m1)``, (rw[bexec_def]));
val GREGS = ``srcbuf env m src /\ th.regs 52 = n2w kind /\ th.regs 53 = n2w off /\ th.regs 54 = n2w n /\ th.regs 55 = n2w a /\
   th.regs 56 = n2w b /\ th.regs 57 = n2w c /\ th.regs 58 = n2w d /\ th.regs 59 = n2w toff /\ th.regs 60 = n2w tn /\
   th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ px < 2048 /\ py < 2048 /\
   paint_ok kind off n a b c d toff tn /\ off + 2 * n <= LENGTH src /\ (kind = 3 ==> toff + tn + 1 <= LENGTH src)``;
val GSEL = ``If (Bin IEq (Reg 52) (Const 1w)) rk_linear (If (Bin IEq (Reg 52) (Const 2w)) rk_radial rk_conic)``;
val gsel_run = stepsthm "GSEL" ``^GREGS /\ kind <> 0 ==>
   ?r'. bexec ^GSEL env th m = (th with regs := r', m) /\ r' 61 = n2w (grad_t src kind a b c d toff tn px py) /\
        !r. r <> 2 /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r`` [
  strip_tac >> `kind <= 3 /\ kind < 4294967296` by (fs[paint_ok_def] >> decide_tac),
  `((n2w kind : word32) = 1w <=> kind = 1) /\ ((n2w kind : word32) = 2w <=> kind = 2)` by fs[wordsTheory.n2w_11, LESS_MOD],
  simp_tac kss [bexec_def, eval_def, binop_def, b2w_ne] >> asm_rewrite_tac[],
  Cases_on `kind = 1` >- (fs[paint_ok_def, max_fixed_def] >> mp_tac lin_t >> (impl_tac >- fs[]) >> strip_tac >>
     qexists_tac `r'` >> asm_rewrite_tac[] >> rpt strip_tac >> first_x_assum irule >> decide_tac),
  Cases_on `kind = 2` >- (fs[paint_ok_def, max_fixed_def] >> mp_tac rad_t >> (impl_tac >- fs[]) >> strip_tac >>
     qexists_tac `r'` >> asm_rewrite_tac[] >> rpt strip_tac >> first_x_assum irule >> decide_tac),
  `kind = 3` by decide_tac >> fs[paint_ok_def, max_fixed_def, turn_def],
  `tn <= 256` by decide_tac,
  qspecl_then [`env`, `m`, `src`, `th`, `a`, `b`, `c`, `toff`, `tn`, `px`, `py`, `d`] mp_tac
     (Q.GENL [`env`, `m`, `src`, `th`, `a`, `b`, `c`, `toff`, `tn`, `px`, `py`, `d`] conic_run) >>
     (impl_tac >- fs[]) >> strip_tac >> qexists_tac `r'` >> asm_rewrite_tac[] >> rpt strip_tac >> first_x_assum irule >> decide_tac];
val grad_run = stepsthm "GRAD" ``^GREGS /\ kind <> 0 /\ bound env 1 = 255 ==>
   ?r'. bexec rk_grad env th m = (th with regs := r', m) /\ r' 0 = gcol src kind off n a b c d toff tn px py /\
        !r. r <> 0 /\ r <> 2 /\ ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r`` [
  strip_tac >> mp_tac gsel_run >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac,
  `kind <= 3 /\ 0 < n /\ n <= 256` by fs[paint_ok_def],
  `kind = 1 \/ kind = 2 \/ kind = 3` by decide_tac,
  `grad_t src kind a b c d toff tn px py <= 65536` by (mp_tac grad_le >> (impl_tac >- asm_rewrite_tac[]) >> simp[]),
  `r' 53 = th.regs 53 /\ r' 54 = th.regs 54` by (qpat_assum `!r. _ ==> r' r = th.regs r` (fn f => conj_tac >> irule f >> decide_tac)),
  rewrite_tac[rk_grad_def, bexec_seq] >> asm_rewrite_tac[] >> simp_tac std_ss [LET_THM, pairTheory.UNCURRY_DEF],
  qspecl_then [`th with regs := r'`, `grad_t src kind a b c d toff tn px py`] mp_tac (Q.GENL [`th`, `t`] stops_run) >>
   (impl_tac >- (asm_simp_tac kss [])) >> strip_tac,
  asm_rewrite_tac[] >> qexists_tac `r''` >> simp_tac kss [gcol_def] >> asm_rewrite_tac[],
  rpt strip_tac >> qpat_x_assum `!r. _ ==> r'' r = _` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >>
   qpat_x_assum `!r. _ ==> r' r = _` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >> simp_tac kss []];
val fill_run = stepsthm "FILL" ``^GREGS /\ bound env 1 = 255 ==>
   ?r'. bexec rk_fill env th m = (th with regs := r', m) /\
        r' 0 = fill src [kind; off; n; a; b; c; d; toff; tn] px py (th.regs 0) /\
        !r. r <> 0 /\ r <> 2 /\ ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r`` [
  strip_tac >> `kind <= 3` by (Cases_on `kind = 0` >> fs[paint_ok_def]) >> `kind < 4294967296` by decide_tac,
  `((n2w kind : word32) <> 0w <=> kind <> 0)` by fs[wordsTheory.n2w_11, LESS_MOD],
  rewrite_tac[rk_fill_def] >> simp_tac kss [bexec_def, eval_def, binop_def, b2w_ne] >> asm_rewrite_tac[],
  Cases_on `kind = 0` >- (asm_simp_tac kss [fill_def] >> qexists_tac `th.regs` >> simp[with_same]),
  mp_tac grad_run >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >> qexists_tac `r'` >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (asm_simp_tac (srw_ss()) [fill_def] >> NO_TAC) >>
   rpt strip_tac >> first_x_assum irule >> decide_tac];
val dm256 = prove(``(a:num) < 256 ==> (a + 256 * q) MOD 256 = a /\ (a + 256 * q) DIV 256 = q``, (strip_tac >> conj_tac >- simp[] >> `a + 256 * q = q * 256 + a` by simp[] >> pop_assum SUBST1_TAC >> simp[ADD_DIV_ADD_DIV, LESS_DIV_EQ_ZERO]));
val chan_pack = prove(``(a:num) < 256 /\ (b:num) < 256 /\ (c:num) < 256 /\ (d:num) < 256 ==>
   chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 0 = a /\ chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 1 = b /\
   chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 2 = c /\ chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 3 = d``, (strip_tac >> `a + 256 * b + 65536 * c + 16777216 * d = a + 256 * (b + 256 * (c + 256 * d))` by simp[] >> pop_assum SUBST1_TAC >>
   `a + 256 * (b + 256 * (c + 256 * d)) < 4294967296` by decide_tac >>
   `2 ** (8 * 1) = 256 /\ 2 ** (8 * 2) = 256 * 256 /\ 2 ** (8 * 3) = 256 * 256 * 256 /\ 2 ** (8 * 0) = 1` by EVAL_TAC >>
   asm_rewrite_tac[chan_def] >> simp_tac std_ss [wordsTheory.w2n_n2w, wordsTheory.dimword_32] >>
   `!X. X DIV 65536 = X DIV 256 DIV 256 /\ X DIV 16777216 = X DIV 256 DIV 256 DIV 256` by simp[DIV_DIV_DIV_MULT] >>
   asm_simp_tac std_ss [LESS_MOD, EXP, dm256] >>
   `c + 256 * d < 256 * 256` by decide_tac >> asm_simp_tac std_ss [dm256, LESS_MOD]));
val premul_clamp = prove(``premul (clamp c)``, (rewrite_tac[clamp_def] >>
   `chan c 0 < 256 /\ chan c 1 < 256 /\ chan c 2 < 256 /\ chan c 3 < 256` by simp[chan_lt] >>
   `MIN (chan c 0) (chan c 3) < 256 /\ MIN (chan c 1) (chan c 3) < 256 /\ MIN (chan c 2) (chan c 3) < 256` by simp[MIN_DEF] >>
   qspecl_then [`MIN (chan c 0) (chan c 3)`, `MIN (chan c 1) (chan c 3)`, `MIN (chan c 2) (chan c 3)`, `chan c 3`] mp_tac
     (Q.GENL [`a`, `b`, `c`, `d`] chan_pack) >> (impl_tac >- asm_rewrite_tac []) >>
   strip_tac >> asm_rewrite_tac [premul_def] >> simp[MIN_DEF]));
val mix_mono = prove(``(x:num) <= x' /\ (y:num) <= y' ==> (x * (256 - w) + y * w + 128) DIV 256 <= (x' * (256 - w) + y' * w + 128) DIV 256``, (strip_tac >> irule DIV_LE_MONOTONE >> `x * (256 - w) <= x' * (256 - w) /\ y * w <= y' * w` by simp[] >> decide_tac));
val premul_pack2 = prove(``A < 256 /\ B < 256 /\ C < 256 /\ D < 256 /\ A <= D /\ B <= D /\ C <= D ==>
   premul (n2w (A + 256 * B + 65536 * C + 16777216 * D) : word32)``, (strip_tac >> qspecl_then [`A`, `B`, `C`, `D`] mp_tac (Q.GENL [`a`, `b`, `c`, `d`] chan_pack) >> (impl_tac >- asm_rewrite_tac []) >>
   strip_tac >> asm_rewrite_tac [premul_def]));
val premul_lerp = stepsthm "PREMUL_LERP" ``premul c0 /\ premul c1 /\ w <= 256 ==> premul (lerp c0 c1 w)`` [
  strip_tac >> simp_tac std_ss [lerp_def, LET_THM],
  irule premul_pack2,
  `!i. chan c0 i < 256 /\ chan c1 i < 256` by simp[chan_lt],
  rpt conj_tac >> TRY (irule mix_lt >> asm_rewrite_tac[] >> NO_TAC) >> irule mix_mono >> fs[premul_def]];
val w_le = prove(``(a:num) <= t /\ ~(b <= t) ==> ((t - a) * 256) DIV (b - a) <= 256``, (strip_tac >> `0 < b - a` by decide_tac >> simp[DIV_LE_X] >> decide_tac));
val premul_step = stepsthm "PREMUL_STEP" ``premul c ==> premul (sstep src off t c k)`` [
  strip_tac >> simp_tac std_ss [sstep_def, LET_THM],
  rpt IF_CASES_TAC >> asm_rewrite_tac [premul_clamp],
  irule premul_lerp >> rewrite_tac [premul_clamp] >> irule w_le >> asm_rewrite_tac []];
val premul_fold = prove(``!l c. premul c ==> premul (FOLDL (sstep src off t) c l)``, (Induct >> rw[] >> first_x_assum irule >> irule premul_step >> asm_rewrite_tac []));
val premul_fill = prove(``premul col ==> premul (fill src g px py col)``, (rw[fill_def, gcol_def, stops_def] >> irule premul_fold >> simp[premul_clamp]));
val fillst_def = Define `fillst (th : thread) (src : word32 list) (g : num list) <=> LENGTH g = 9 /\ th.regs 52 = n2w (HD g) /\
  (HD g <> 0 ==> th.regs 53 = n2w (EL 1 g) /\ th.regs 54 = n2w (EL 2 g) /\ th.regs 55 = n2w (EL 3 g) /\ th.regs 56 = n2w (EL 4 g) /\
     th.regs 57 = n2w (EL 5 g) /\ th.regs 58 = n2w (EL 6 g) /\ th.regs 59 = n2w (EL 7 g) /\ th.regs 60 = n2w (EL 8 g) /\
     paint_ok (EL 0 g) (EL 1 g) (EL 2 g) (EL 3 g) (EL 4 g) (EL 5 g) (EL 6 g) (EL 7 g) (EL 8 g) /\
     EL 1 g + 2 * EL 2 g <= LENGTH src /\ (EL 0 g = 3 ==> EL 7 g + EL 8 g + 1 <= LENGTH src))`;
val fillst_frame = prove(``fillst th src g /\ (!r. 52 <= r /\ r <= 60 ==> r' r = th.regs r) ==>
   fillst (th with regs := r') src g``, (rw[fillst_def] >> fs[]));
val len9 = prove(``LENGTH (g : num list) = 9 ==> ?k off n a b c d toff tn. g = [k; off; n; a; b; c; d; toff; tn]``, (strip_tac >> fs[listTheory.LENGTH_EQ_NUM_compute] >> rpt BasicProvers.VAR_EQ_TAC >> simp[]));
val fill_g = prove(``srcbuf env m src /\ fillst th src g /\ th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\
   px < 2048 /\ py < 2048 /\ bound env 1 = 255 ==>
   ?r'. bexec rk_fill env th m = (th with regs := r', m) /\ r' 0 = fill src g px py (th.regs 0) /\
        !r. r <> 0 /\ r <> 2 /\ ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r``, (strip_tac >> `LENGTH g = 9` by fs[fillst_def] >> drule len9 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
   Cases_on `k = 0`
   >- (fs[fillst_def] >> rewrite_tac[rk_fill_def] >> asm_simp_tac kss [bexec_def, eval_def, binop_def, b2w_ne, fill_def] >>
       qexists_tac `th.regs` >> simp[with_same]) >>
   irule fill_run >> fs[fillst_def]));

Theorem stopstep_run = stopstep_run;
Theorem stops_run = stops_run;
Theorem grad_run = grad_run;
Theorem fill_run = fill_run;
Theorem fill_g = fill_g;
Theorem fillst_frame = fillst_frame;
Theorem premul_fill = premul_fill;
Theorem premul_clamp = premul_clamp;
Theorem b2w_ne = b2w_ne;
Theorem stopa_exact = stopa_exact;
Theorem stopb_exact = stopb_exact;
Theorem lin_t = lin_t;
Theorem rad_t = rad_t;
Theorem grad_le = grad_le;
Theorem gsel_run = gsel_run;
Theorem premul_step = premul_step;
Theorem premul_fold = premul_fold;
Theorem bexec_seq = bexec_seq;
Theorem len9 = len9;
