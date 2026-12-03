(* fahrdraw's core against the specification: core/fd.pnk's check answers 0 exactly when decode accepts the buffer's words, with its
   size and count, and every image's pixels lie inside the sources (check_correct); and begin writes a buffer that decode accepts
   (begin_correct). emit's proof is in fdEmit. *)
Theory fdCore
Ancestors
  panSem panLang fdCoreProg fdSpec fdRaster gpuMachine
Libs
  preamble wordsLib gpuTacsLib blastLib

(* ---- The helpers: a command's size, and whether its words are valid ---- *)

val csz_def = Define `csz (v : word64) = if v = 1w then 2n else if v = 2w then 6 else if v = 3w then 8 else if v = 4w then 2 else if v = 5w then 15 else if v = 6w then 10 else if v = 7w then 10 else if v = 8w then 5 else if v = 9w then 8 else if v = 10w then 2 else 0`;
val csize_correct = prove(``FLOOKUP s.locals «op» = SOME (ValWord v) ==>
   evaluate (csize_body, s) = (SOME (Return (ValWord (n2w (csz v)))), s with locals := FEMPTY)``,
  strip_tac >> simp[csize_body_def] >> rpt (CHANGED_TAC (fs (flag :: run_ss)) ORELSE IF_CASES_TAC) >> fs[csz_def, panSemTheory.state_component_equality]);
val cvalid_def = Define `
  cvalid ilen (oc : word32) (args : word32 list) <=>
    if oc = 1w then premul (EL 0 args)
    else if oc = 2w then premul (EL 4 args) /\ w2n (EL 0 args) <= 2048 /\ w2n (EL 1 args) <= 2048 /\
                        w2n (EL 2 args) <= 2048 /\ w2n (EL 3 args) <= 2048
    else if oc = 3w then premul (EL 6 args) /\ w2n (EL 0 args) < 32768 /\ w2n (EL 1 args) < 32768 /\ w2n (EL 2 args) < 32768 /\
                        w2n (EL 3 args) < 32768 /\ w2n (EL 4 args) < 32768 /\ w2n (EL 5 args) < 32768
    else if oc = 4w then w2n (EL 0 args) <= 1
    else if oc = 5w then
      image_ok (w2n (EL 1 args)) (w2n (EL 2 args)) (w2n (EL 3 args)) (w2n (EL 4 args)) (w2n (EL 5 args)) (w2n (EL 6 args))
               (w2n (EL 7 args)) (w2n (EL 8 args)) (w2n (EL 9 args)) (w2n (EL 10 args)) (w2n (EL 11 args)) (w2n (EL 12 args))
               (w2n (EL 13 args)) /\
      w2n (EL 0 args) + ((w2n (EL 2 args) - 1) * w2n (EL 3 args) + w2n (EL 1 args)) <= ilen
    else if oc = 6w then
      premul (EL 8 args) /\
      glyph_ok (w2n (EL 1 args)) (w2n (EL 2 args)) (w2n (EL 3 args)) (w2n (EL 4 args)) (w2n (EL 5 args)) (w2n (EL 6 args))
               (w2n (EL 7 args)) /\
      w2n (EL 0 args) + ((w2n (EL 3 args) + w2n (EL 5 args) - 1) * w2n (EL 1 args) + (w2n (EL 2 args) + w2n (EL 4 args) - 1) DIV 4) < ilen
    else if oc = 7w then
      paint_ok (w2n (EL 0 args)) (w2n (EL 1 args)) (w2n (EL 2 args)) (w2n (EL 3 args)) (w2n (EL 4 args)) (w2n (EL 5 args))
               (w2n (EL 6 args)) (w2n (EL 7 args)) (w2n (EL 8 args)) /\
      (w2n (EL 0 args) = 0 \/ (w2n (EL 1 args) + 2 * w2n (EL 2 args) <= ilen /\
                               (w2n (EL 0 args) = 3 ==> w2n (EL 7 args) + w2n (EL 8 args) + 1 <= ilen)))
    else if oc = 8w then w2n (EL 0 args) <= 2048 /\ w2n (EL 1 args) <= 2048 /\ w2n (EL 2 args) <= 2048 /\ w2n (EL 3 args) <= 2048
    else if oc = 9w then w2n (EL 0 args) <= 1 /\ w2n (EL 1 args) < 32768 /\ w2n (EL 2 args) < 32768 /\ w2n (EL 3 args) < 32768 /\
                        w2n (EL 4 args) < 32768 /\ w2n (EL 5 args) < 32768 /\ w2n (EL 6 args) < 32768
    else if oc = 10w then premul (EL 0 args)
    else F`;
val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val w2w_lemmas = map blastLib.BBLAST_PROVE [
  ``(w2w (c:word32) : word64) >> 24 = w2w (c >>> 24)``,
  ``(((w2w (c:word32) : word64) >> 8) && 255w) = w2w ((c >>> 8) && 255w)``,
  ``(((w2w (c:word32) : word64) >> 16) && 255w) = w2w ((c >>> 16) && 255w)``,
  ``((w2w (c:word32) : word64) && 255w) = w2w (c && 255w)``,
  ``(255w && (w2w (c:word32) : word64)) = w2w (255w && c)``,
  ``((w2w (x:word32) : word64) <+ w2w y) = (x <+ y)``,
  ``((2048w : word64) <+ w2w (x:word32)) = (2048w <+ x)``,
  ``((32767w : word64) <+ w2w (x:word32)) = (32767w <+ x)``,
  ``((1w : word64) <+ w2w (x:word32)) = (1w <+ x)``,
  ``((w2w (x:word32) : word64) = 1w) = (x = 1w)``,
  ``((w2w (x:word32) : word64) = 2w) = (x = 2w)``,
  ``((w2w (x:word32) : word64) = 3w) = (x = 3w)``,
  ``((w2w (x:word32) : word64) = 4w) = (x = 4w)``,
  ``((w2w (x:word32) : word64) = 5w) = (x = 5w)``,
  ``((w2w (x:word32) : word64) = 6w) = (x = 6w)``,
  ``((w2w (x:word32) : word64) = 7w) = (x = 7w)``,
  ``((w2w (x:word32) : word64) = 8w) = (x = 8w)``,
  ``((w2w (x:word32) : word64) = 9w) = (x = 9w)``,
  ``((w2w (x:word32) : word64) = 10w) = (x = 10w)``,
  ``((w2w (x:word32) : word64) = 64w) = (x = 64w)``,
  ``((w2w (x:word32) : word64) = 256w) = (x = 256w)``,
  ``((w2w (x:word32) : word64) = w2w y) = (x = y)``,
  ``((3w : word64) <+ w2w (x:word32)) = (3w <+ x)``,
  ``((256w : word64) <+ w2w (x:word32)) = (256w <+ x)``,
  ``((65535w : word64) <+ w2w (x:word32)) = (65535w <+ x)``,
  ``((8192w : word64) <+ w2w (x:word32)) = (8192w <+ x)``,
  ``((65536w : word64) <+ w2w (x:word32)) = (65536w <+ x)``,
  ``((255w : word64) <+ w2w (x:word32)) = (255w <+ x)``,
  ``((w2w (x:word32) : word64) <=+ w2w y) = (x <=+ y)``];
val csz_pos = prove(``0 < csz (w2w (oc:word32)) ==> oc = 1w \/ oc = 2w \/ oc = 3w \/ oc = 4w \/ oc = 5w \/ oc = 6w \/ oc = 7w \/ oc = 8w \/ oc = 9w \/ oc = 10w``,
  rw[csz_def] >> fs w2w_lemmas);
val lsr_n2w = prove(``(x:word32) >>> k = n2w (w2n x DIV 2 ** k)``,
  ONCE_REWRITE_TAC [GSYM wordsTheory.w2n_11] >> REWRITE_TAC [wordsTheory.w2n_lsr, wordsTheory.w2n_n2w] >>
  CONV_TAC SYM_CONV >> irule LESS_MOD >> irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n x` >>
  REWRITE_TAC [wordsTheory.w2n_lt] >> irule DIV_LESS_EQ >> simp[]);
val and255 = prove(``(n2w a : word32) && 255w = n2w (a MOD 256)``,
  `(255w:word32) = n2w (2 ** 8 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[wordsTheory.WORD_AND_EXP_SUB1] >> EVAL_TAC);
val and_c = prove(``(c:word32) && 255w = n2w (w2n c MOD 256)``, mp_tac (Q.INST [`a` |-> `w2n (c:word32)`] and255) >> simp[]);
val premul_w = prove(``premul (c:word32) <=> ~(c >>> 24 <+ c && 255w) /\ ~(c >>> 24 <+ (c >>> 8) && 255w) /\ ~(c >>> 24 <+ (c >>> 16) && 255w)``,
  rewrite_tac[lsr_n2w, and_c, and255, wordsTheory.WORD_LO, premul_def, chan_def] >>
  `w2n c < 4294967296` by (assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> fs[]) >>
  `w2n c DIV 16777216 < 256` by simp[DIV_LT_X] >>
  `!x. x MOD 256 MOD 4294967296 = x MOD 256` by (gen_tac >> `x MOD 256 < 256` by simp[] >> `x MOD 256 < 4294967296` by decide_tac >> simp[]) >>
  `w2n c DIV 256 < 4294967296 /\ w2n c DIV 65536 < 4294967296` by (conj_tac >> irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n c` >> simp[DIV_LESS_EQ]) >>
  simp[NOT_LESS]);
val lo_lit = prove(``k < 4294967296 ==> ((n2w k : word32) <+ x <=> k < w2n x)``, rw[wordsTheory.WORD_LO]);
val img_end = prove(``(x:word32) <> 0w /\ ~(2048w <+ x) /\ ~(2048w <+ y) /\ ilen < 18446744073709551616 ==>
   ((n2w ilen : word64) <+ w2w (o' : word32) + ((w2w x - 1w) * w2w (y : word32) + w2w (z : word32)) <=> ilen < w2n o' + ((w2n x - 1) * w2n y + w2n z))``,
  strip_tac >> `w2n x <= 2048 /\ w2n y <= 2048 /\ 0 < w2n x` by (fs[WORD_NOT_LOWER, WORD_LS] >> Cases_on `x` >> fs[]) >>
  `w2n o' < 4294967296 /\ w2n z < 4294967296` by (rpt conj_tac >> mp_tac (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> simp[]) >>
  `(w2n x - 1) * w2n y <= 2048 * 2048` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  `(w2w x : word64) - 1w = n2w (w2n x - 1)` by simp[w2w_def, n2w_sub] >>
  `w2n y * (w2n x - 1) <= 4194304` by (`w2n y * (w2n x - 1) = (w2n x - 1) * w2n y` by simp[] >> decide_tac) >>
  `w2n o' + (w2n z + w2n y * (w2n x - 1)) < 18446744073709551616` by decide_tac >>
  simp[w2w_def, word_mul_n2w, word_add_n2w, word_lo_n2w]);
val img_end2 = prove(``(x:word32) <> 0w /\ ~(2048w <+ x) /\ ~(2048w <+ y) /\ ilen < 18446744073709551616 ==>
   ((n2w ilen : word64) <+ w2w (o' : word32) + w2w (z : word32) + w2w (y : word32) * (w2w x + -1w) <=>
    ilen < w2n o' + ((w2n x - 1) * w2n y + w2n z))``,
  strip_tac >> drule_all img_end >> disch_then (qspecl_then [`z`, `o'`] (SUBST1_TAC o SYM)) >>
  `(w2w x : word64) + -1w = w2w x - 1w` by rewrite_tac[word_sub_def] >> pop_assum SUBST1_TAC >>
  `w2w o' + w2w z + w2w y * (w2w x - 1w) = (w2w o' + ((w2w x - 1w) * w2w y + w2w z) : word64)` by
     (simp[WORD_MULT_COMM] >> metis_tac[WORD_ADD_COMM, WORD_ADD_ASSOC]) >> pop_assum SUBST1_TAC >> rewrite_tac[]);
val w2w0 = blastLib.BBLAST_PROVE ``((w2w (x:word32) : word64) = 0w) = (x = 0w)``;
(* The glyph's fields as numbers: its widths, rows and the end of its coverages in the sources. *)
local open wordsTheory arithmeticTheory in
val w2n32 = prove(``w2n (x:word32) < 4294967296``, mp_tac (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> simp[]);
val g_wide = prove(``((w2w (s:word32) << (2:num)) : word64) <+ w2w (x:word32) + w2w y <=> 4 * w2n s < w2n x + w2n (y:word32)``,
  assume_tac (Q.INST [`x` |-> `s`] w2n32) >> assume_tac w2n32 >> assume_tac (Q.INST [`x` |-> `y`] w2n32) >>
  simp[w2w_def, WORD_MUL_LSL, word_mul_n2w, word_add_n2w, word_lo_n2w]);
val g_rows = prove(``(0x10000w : word64) <+ w2w (x:word32) + w2w y <=> 65536 < w2n x + w2n (y:word32)``,
  assume_tac w2n32 >> assume_tac (Q.INST [`x` |-> `y`] w2n32) >> simp[w2w_def, word_add_n2w, word_lo_n2w]);
val asr_lsr = blastLib.BBLAST_PROVE ``(w:word64) <+ 0x8000000000000000w ==> w >> 2 = w >>> 2``;
val asr2 = prove(``a < 9223372036854775808 ==> (n2w a : word64) >> (2:num) = n2w (a DIV 4)``,
  strip_tac >> `(n2w a : word64) <+ 0x8000000000000000w` by simp[word_lo_n2w] >> drule asr_lsr >> disch_then SUBST1_TAC >>
  rewrite_tac[GSYM w2n_11, w2n_lsr] >> simp[] >> simp[DIV_LT_X]);
val bnd2048 = prove(``!a:num. a <= 2048 ==> a * 65536 <= 134217728``, decide_tac);
val arith_fits = prove(``!o' p d. (o':num) < 4294967296 /\ (p:num) <= 134217728 /\ (d:num) < 9223372036854775808 ==> o' + (p + d) < 18446744073709551616``, decide_tac);
val divb = prove(``!a b. (a:num) < 4294967296 /\ (b:num) < 4294967296 ==> (a + b - 1) DIV 4 < 9223372036854775808``,
  rpt strip_tac >> `(a + b - 1) DIV 4 <= a + b - 1` by simp[DIV_LESS_EQ] >> decide_tac);
val g_fits = prove(``0 < w2n (w:word32) /\ 0 < w2n (h:word32) /\ w2n y + w2n h <= 65536 /\ w2n (s:word32) <= 2048 /\ ilen < 18446744073709551616 ==>
   ((w2w (o':word32) + (w2w x + w2w w + -1w) >> (2:num) + w2w s * (w2w (y:word32) + w2w h + -1w) : word64) <+ n2w ilen <=>
    w2n o' + ((w2n y + w2n h - 1) * w2n s + (w2n (x:word32) + w2n w - 1) DIV 4) < ilen)``,
  strip_tac >> map_every (fn v => assume_tac (Q.INST [`x` |-> v] w2n32)) [`o'`, `x`, `w`, `y`, `h`, `s`] >>
  `!a. 0 < a ==> (n2w a + -1w : word64) = n2w (a - 1)` by (rpt strip_tac >> `n2w a + -1w = (n2w a - 1w : word64)` by rewrite_tac[word_sub_def] >> pop_assum SUBST1_TAC >> simp[n2w_sub]) >>
  simp[w2w_def, word_add_n2w] >>
  `w2n x + w2n w - 1 < 9223372036854775808` by fs[] >> simp[asr2] >>
  qpat_x_assum `!a. _` kall_tac >>
  `w2n s * (w2n h + w2n y - 1) <= 134217728` by
     (irule LESS_EQ_TRANS >> qexists_tac `w2n s * 65536` >> conj_tac >- fs[LE_MULT_LCANCEL] >> irule bnd2048 >> first_assum ACCEPT_TAC) >>
  `(w2n w + w2n x - 1) DIV 4 < 9223372036854775808` by (irule divb >> conj_tac >> first_assum ACCEPT_TAC) >>
  `w2n o' + (w2n s * (w2n h + w2n y - 1) + (w2n w + w2n x - 1) DIV 4) < 18446744073709551616` by
     (irule arith_fits >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[word_mul_n2w, word_add_n2w, word_lo_n2w]);
val ne0 = prove(``(x:word32) <> 0w <=> 0 < w2n x``, Cases_on `x` >> fs[wordsTheory.dimword_32] >> decide_tac);

val l_add = prove(``w2n ((w2w (x:word32) + w2w (y:word32)) : word64) = w2n x + w2n y``,
  assume_tac w2n32 >> assume_tac (Q.INST [`x` |-> `y`] w2n32) >> fs[w2w_def, word_add_n2w]);
val l_shl = prove(``w2n ((w2w (s:word32) << (2:num)) : word64) = 4 * w2n s``,
  assume_tac (Q.INST [`x` |-> `s`] w2n32) >> fs[w2w_def, WORD_MUL_LSL, word_mul_n2w]);
val l_fits = prove(``0 < w2n (w:word32) /\ 0 < w2n (h:word32) /\ w2n y + w2n h <= 65536 /\ w2n (s:word32) <= 2048 ==>
   w2n ((w2w (o':word32) + (w2w x + w2w w + -1w) >> (2:num) + w2w s * (w2w (y:word32) + w2w h + -1w)) : word64) =
    w2n o' + ((w2n y + w2n h - 1) * w2n s + (w2n (x:word32) + w2n w - 1) DIV 4)``,
  strip_tac >> map_every (fn v => assume_tac (Q.INST [`x` |-> v] w2n32)) [`o'`, `x`, `w`, `y`, `h`, `s`] >>
  `!a. 0 < a ==> (n2w a + -1w : word64) = n2w (a - 1)` by (rpt strip_tac >> `n2w a + -1w = (n2w a - 1w : word64)` by rewrite_tac[word_sub_def] >> pop_assum SUBST1_TAC >> simp[n2w_sub]) >>
  simp[w2w_def, word_add_n2w] >>
  `w2n x + w2n w - 1 < 9223372036854775808` by fs[] >> simp[asr2] >>
  qpat_x_assum `!a. _` kall_tac >>
  `w2n s * (w2n h + w2n y - 1) <= 134217728` by
     (irule LESS_EQ_TRANS >> qexists_tac `w2n s * 65536` >> conj_tac >- fs[LE_MULT_LCANCEL] >> irule bnd2048 >> first_assum ACCEPT_TAC) >>
  `(w2n w + w2n x - 1) DIV 4 < 9223372036854775808` by (irule divb >> conj_tac >> first_assum ACCEPT_TAC) >>
  `w2n o' + (w2n s * (w2n h + w2n y - 1) + (w2n w + w2n x - 1) DIV 4) < 18446744073709551616` by
     (irule arith_fits >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[word_mul_n2w, word_add_n2w]);
val glyph_tac = fs [WORD_NOT_LOWER, WORD_LO, WORD_LS, g_wide, g_rows, ne0, w2n_w2w] >>
   TRY (qpat_x_assum `_ <+ n2w ilen` mp_tac >> DEP_REWRITE_TAC [g_fits] >> simp[] >> strip_tac) >>
   TRY (qpat_x_assum `~(_ <+ n2w ilen)` mp_tac >> DEP_REWRITE_TAC [g_fits] >> simp[] >> strip_tac) >>
   fs[cvalid_def, glyph_ok_def, max_side_def, max_rows_def, premul_w, WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL, WORD_LO, WORD_LS] >> TRY decide_tac >>
   fs[l_add, l_shl] >>
   TRY (qpat_x_assum `_ <= w2n _` mp_tac) >> TRY (qpat_x_assum `w2n _ < _` mp_tac) >>
   DEP_REWRITE_TAC [l_fits, LESS_MOD] >> rpt conj_tac >> fs[] >> TRY decide_tac;
end;
(* The paint command's fields as numbers: its stops' end and its table's end in the sources. *)
local open wordsTheory arithmeticTheory in
val p_stops = prove(``ilen < 18446744073709551616 ==>
   ((n2w ilen : word64) <+ w2w (o':word32) + w2w (s:word32) << 1 <=> ilen < w2n o' + 2 * w2n s)``,
  strip_tac >> assume_tac (Q.INST [`x` |-> `o'`] w2n32) >> assume_tac (Q.INST [`x` |-> `s`] w2n32) >>
  simp[w2w_def, WORD_MUL_LSL, word_mul_n2w, word_add_n2w, word_lo_n2w]);
val p_table = prove(``ilen < 18446744073709551616 ==>
   ((n2w ilen : word64) <+ w2w (t:word32) + w2w (n:word32) + 1w <=> ilen < w2n t + w2n n + 1)``,
  strip_tac >> assume_tac (Q.INST [`x` |-> `t`] w2n32) >> assume_tac (Q.INST [`x` |-> `n`] w2n32) >>
  simp[w2w_def, word_add_n2w, word_lo_n2w]);
(* The paint closer works on the command's fields alone: it drops the facts about the state, so the simplifier does not see the memory. *)
val cvp = prove(``cvalid ilen 7w args <=>
    paint_ok (w2n (EL 0 args)) (w2n (EL 1 args)) (w2n (EL 2 args)) (w2n (EL 3 args)) (w2n (EL 4 args)) (w2n (EL 5 args))
             (w2n (EL 6 args)) (w2n (EL 7 args)) (w2n (EL 8 args)) /\
    (w2n (EL 0 args) = 0 \/ (w2n (EL 1 args) + 2 * w2n (EL 2 args) <= ilen /\
                             (w2n (EL 0 args) = 3 ==> w2n (EL 7 args) + w2n (EL 8 args) + 1 <= ilen)))``, simp[cvalid_def]);
val w2n_nums = map (fn k => prove(mk_eq (mk_eq (``w2n (x:word32)``, numSyntax.term_of_int k), mk_eq (``x:word32``, ``n2w ^(numSyntax.term_of_int k) : word32``)),
   Cases_on `x` >> simp[])) [1, 2, 3, 64, 256];
val w2n_addk = prove(``k < 4294967296 ==> w2n ((w2w (t:word32) : word64) + n2w k) = w2n t + k``,
  strip_tac >> assume_tac (Q.ISPEC `t:word32` w2n_lt) >> fs[] >> simp[w2w_def, word_add_n2w, w2n_n2w]);
val zlt = prove(``0 < w2n (x:word32) <=> x <> 0w``, Cases_on `x` >> simp[]);
val le3 = prove(``w2n (x:word32) <= 3 <=> x = 0w \/ x = 1w \/ x = 2w \/ x = 3w``,
  Cases_on `x` >> fs[] >> `n <= 3 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3` by decide_tac >> simp[]);
fun no_state a = not (exists (fn v => fst (dest_var v) = "s") (free_vars a));
val paint_tac = POP_ASSUM_LIST (MAP_EVERY assume_tac o rev o filter (no_state o concl)) >>
  rewrite_tac[cvp, paint_ok_def, max_fixed_def, turn_def] >> fs[WORD_LO, WORD_LS, WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL] >>
  `ilen MOD 18446744073709551616 = ilen` by simp[] >> fs (w2n_nums @ [w2n_addk, zlt, le3]) >> rw[] >> fs[zlt] >> TRY decide_tac;
end;
val cmd_ok_correct = prove(``s.locals = FEMPTY |+ («a», ValWord a) |+ («op», ValWord (w2w oc)) |+ («z», ValWord (n2w (csz (w2w oc)))) |+ («ilen», ValWord (n2w ilen)) /\
   0 < csz (w2w oc) /\ ilen < 18446744073709551616 /\
   (!j. j < csz (w2w oc) ==> a + n2w (8 * j) IN s.memaddrs /\ s.memory (a + n2w (8 * j)) = Word (w2w (EL j (oc :: args)))) ==>
   ?r. evaluate (cmd_ok_body, s) = (SOME (Return (ValWord r)), s with locals := FEMPTY) /\ (r = 0w <=> cvalid ilen oc args)``,
  (strip_tac >> drule csz_pos >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> fs[csz_def] >>
  map_every (fn j => TRY (qpat_assum `!j. j < _ ==> _` (qspec_then [QUOTE (Int.toString j)] (assume_tac o SIMP_RULE (srw_ss()) [])))) (List.tabulate (15, I)) >>
  simp[cmd_ok_body_def] >> rpt (CHANGED_TAC (fs (pss @ w2w_lemmas @ [FLOOKUP_UPDATE, img_end, img_end2, w2w0, p_stops, p_table])) ORELSE IF_CASES_TAC) >>
  ((fs[cvalid_def, image_ok_def, max_side_def, premul_w, panSemTheory.state_component_equality, wordsTheory.WORD_NOT_LOWER, wordsTheory.WORD_NOT_LOWER_EQUAL, wordsTheory.WORD_LO, wordsTheory.WORD_LS, wordsTheory.w2n_w2w] >> TRY decide_tac >> NO_TAC) ORELSE
  (paint_tac >> NO_TAC) ORELSE glyph_tac)));


(* ---- Calls ---- *)
val core_lookup = prove(``core_in c ==>
  FLOOKUP c «csize» = SOME ([(«op», One)], csize_body, One) /\
  FLOOKUP c «cmd_ok» = SOME ([(«a», One); («op», One); («z», One); («ilen», One)], cmd_ok_body, One)``,
  rw[fdCoreProgTheory.core_in_def] >> first_x_assum irule >> simp[fdCoreProgTheory.core_code_def]);
val shl3 = prove(``(n2w p << 3) = (n2w (8 * p) : word64)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val call_csize = prove(``core_in t.code /\ eval t e = SOME (ValWord v) /\ t.clock <> 0 ==>
  evaluate (DecCall rt One «csize» [e] p1, t) =
    (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (n2w (csz v))) (t with clock := t.clock - 1)))``,
  strip_tac >> drule core_lookup >> strip_tac >>
  simp[Once evaluate_def, lookup_code_def, shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («op», ValWord v)`, `v`] mp_tac (Q.GENL [`s`, `v`] csize_correct) >>
  simp[FLOOKUP_UPDATE] >> disch_then kall_tac >>
  simp[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; clock := t.clock - 1|> = t with clock := t.clock - 1` by simp[panSemTheory.state_component_equality] >>
  simp[]);

val wcells_def = Define `wcells (s : (64, 'ffi) panSem$state) b wl <=>
  !q. q < LENGTH wl ==> b + n2w (8 * q) IN s.memaddrs /\ s.memory (b + n2w (8 * q)) = Word (w2w (EL q (wl : word32 list)))`;
val csz_le = prove(``csz v <= 15``, rw[csz_def]);
val cmd_ok_at = prove(``s.locals = FEMPTY |+ («a», ValWord (b + n2w (8 * p))) |+ («op», ValWord (w2w (EL p wl))) |+ («z», ValWord (n2w (csz (w2w (EL p wl))))) |+ («ilen», ValWord (n2w ilen)) /\
   0 < csz (w2w (EL p wl)) /\ p + csz (w2w (EL p wl)) <= LENGTH wl /\ wcells s b wl /\ ilen < 18446744073709551616 ==>
   ?r. evaluate (cmd_ok_body, s) = (SOME (Return (ValWord r)), s with locals := FEMPTY) /\ (r = 0w <=> cvalid ilen (EL p wl) (DROP (p + 1) wl))``,
  strip_tac >> irule cmd_ok_correct >> simp[] >> qexists_tac `b + n2w (8 * p)` >> simp[] >> rpt strip_tac >>
  fs[wcells_def] >> first_x_assum (qspec_then `p + j` mp_tac) >> impl_tac >- decide_tac >>
  simp[GSYM word_add_n2w, LEFT_ADD_DISTRIB, WORD_ADD_ASSOC] >>
  `EL j (EL p wl :: DROP (p + 1) wl) = EL (p + j) wl` suffices_by simp[] >>
  Cases_on `j` >> simp[rich_listTheory.EL_DROP, ADD1]);
val call_cmd_ok = prove(``core_in t.code /\ eval t e1 = SOME (ValWord (b + n2w (8 * p))) /\ eval t e2 = SOME (ValWord (w2w (EL p wl))) /\
   eval t e3 = SOME (ValWord (n2w (csz (w2w (EL p wl))))) /\ eval t e4 = SOME (ValWord (n2w ilen)) /\ ilen < 18446744073709551616 /\
   0 < csz (w2w (EL p wl)) /\ p + csz (w2w (EL p wl)) <= LENGTH wl /\ wcells t b wl /\ t.clock <> 0 ==>
   ?r. (r = 0w <=> cvalid ilen (EL p wl) (DROP (p + 1) wl)) /\
     (FLOOKUP t.locals rv = SOME (ValWord r0) ==>
        evaluate (Call (SOME (SOME (Local, rv), NONE)) «cmd_ok» [e1; e2; e3; e4], t) =
          (NONE, set_var rv (ValWord r) (t with clock := t.clock - 1))) /\
     evaluate (DecCall rt One «cmd_ok» [e1; e2; e3; e4] p1, t) =
      (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord r) (t with clock := t.clock - 1)))``,
  strip_tac >> drule core_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord (b + n2w (8 * p))) |+ («op», ValWord (w2w (EL p wl))) |+ («z», ValWord (n2w (csz (w2w (EL p wl))))) |+ («ilen», ValWord (n2w ilen))`]
    mp_tac (Q.GEN `s` cmd_ok_at) >>
  impl_tac >- fs[wcells_def, dec_clock_def] >> strip_tac >> qexists_tac `r` >> simp[] >>
  simp[Once evaluate_def, lookup_code_def, shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM] >>
  simp[Once evaluate_def, lookup_code_def, shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM] >>
  simp[fix_clock_def, dec_clock_def, shape_of_def, is_valid_value_def, set_kvar_def] >>
  `t with <|locals := t.locals; clock := t.clock - 1|> = t with clock := t.clock - 1` by simp[panSemTheory.state_component_equality] >>
  simp[]);

val dpre_def = Define `
  dpre ilen 0 ws = SOME ws /\
  dpre ilen (SUC m) [] = NONE /\
  dpre ilen (SUC m) ((oc : word32) :: ws) =
    if 0 < csz (w2w oc) /\ csz (w2w oc) - 1 <= LENGTH ws /\ cvalid ilen oc ws then dpre ilen m (DROP (csz (w2w oc) - 1) ws) else NONE`;
val call_cmd_ok_asg = prove(``core_in t.code /\ eval t e1 = SOME (ValWord (b + n2w (8 * p))) /\ eval t e2 = SOME (ValWord (w2w (EL p wl))) /\
   eval t e3 = SOME (ValWord (n2w (csz (w2w (EL p wl))))) /\ eval t e4 = SOME (ValWord (n2w ilen)) /\ ilen < 18446744073709551616 /\
   0 < csz (w2w (EL p wl)) /\ p + csz (w2w (EL p wl)) <= LENGTH wl /\ wcells t b wl /\ t.clock <> 0 /\ FLOOKUP t.locals rv = SOME (ValWord r0) ==>
   ?r. (r = 0w <=> cvalid ilen (EL p wl) (DROP (p + 1) wl)) /\
        evaluate (Call (SOME (SOME (Local, rv), NONE)) «cmd_ok» [e1; e2; e3; e4], t) =
          (NONE, set_var rv (ValWord r) (t with clock := t.clock - 1))``,
  strip_tac >> drule_all call_cmd_ok >> metis_tac[]);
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
fun is_while t = (fst (dest_const (fst (strip_comb t))) = "While") handle _ => false;
val loop_tm = find_term is_while (rhs (concl check_body_def));
val ev_core2 = LIST_CONJ (filter (fn th => not (gpuTacsLib.has_con "While" th orelse gpuTacsLib.has_con "DecCall" th orelse gpuTacsLib.has_con "Call" th)) (CONJUNCTS panSemTheory.evaluate_def));
val pss2 = ev_core2 :: tl run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val lss = [shl3, dec_clock_def, wcells_def, word_add_n2w, mem_load_def];
val lo_n2w = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[word_lo_n2w]);
val ls_n2w = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <=+ (n2w b : word64) <=> a <= b)``, simp[word_ls_n2w]);
val csz_mod = prove(``csz v MOD 18446744073709551616 = csz v``, assume_tac csz_le >> simp[]);

(* ---- check: the loop over the commands, then the whole ---- *)
val loop_correct = prove(``!m t p j.
  core_in t.code /\ wcells t b wl /\ LENGTH wl < 2 ** 58 /\
  FLOOKUP t.locals «b» = SOME (ValWord b) /\ FLOOKUP t.locals «n» = SOME (ValWord (n2w (LENGTH wl))) /\
  FLOOKUP t.locals «ilen» = SOME (ValWord (n2w ilen)) /\ ilen < 18446744073709551616 /\
  FLOOKUP t.locals «count» = SOME (ValWord (n2w (j + m))) /\ j + m < 2 ** 32 /\
  FLOOKUP t.locals «pc» = SOME (ValWord (n2w p)) /\ FLOOKUP t.locals «i» = SOME (ValWord (n2w j)) /\
  (?r0. FLOOKUP t.locals «r» = SOME (ValWord r0)) /\
  FLOOKUP t.locals «a» = NONE /\ FLOOKUP t.locals «op» = NONE /\ FLOOKUP t.locals «z» = NONE /\
  p <= LENGTH wl /\ 3 * (LENGTH wl - p) + 3 < t.clock ==>
  ?ck lc. case dpre ilen m (DROP p wl) of
    SOME rest => evaluate (^loop_tm, t) = (NONE, t with <|locals := lc; clock := ck|>) /\
                 FLOOKUP lc «pc» = SOME (ValWord (n2w (LENGTH wl - LENGTH rest))) /\
                 (!x. x <> «pc» /\ x <> «i» /\ x <> «r» ==> FLOOKUP lc x = FLOOKUP t.locals x)
  | NONE => ?r. r <> 0w /\ evaluate (^loop_tm, t) = (SOME (Return (ValWord r)), t with <|locals := FEMPTY; clock := ck|>)``,
  Induct >-
  (rpt strip_tac >> simp[dpre_def] >> qexists_tac `t.clock` >> qexists_tac `t.locals` >> simp[Once panSemTheory.evaluate_def] >> fs (pss @ lss) >> simp[panSemTheory.state_component_equality]) >>
  (rpt strip_tac >> `j < j + SUC m /\ j + SUC m < 2 ** 64 /\ j < 2 ** 64 /\ LENGTH wl < 2 ** 64 /\ p < 2 ** 64` by fs[] >>
   once_rewrite_tac [panSemTheory.evaluate_def] >> fs (pss @ lss @ [lo_n2w, ls_n2w]) >>
   Cases_on `p = LENGTH wl` >- (fs[dpre_def, DROP_LENGTH_NIL] >> rpt (CHANGED_TAC (fs (pss @ lss @ [lo_n2w, ls_n2w])) ORELSE IF_CASES_TAC) >>
      fs[panSemTheory.state_component_equality])) >>
  (`p < LENGTH wl` by decide_tac >> `DROP p wl = EL p wl :: DROP (p + 1) wl` by simp[rich_listTheory.DROP_EL_CONS] >>
   first_assum (qspec_then `p` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
   `csz (w2w (EL p wl)) <= 15 /\ p + csz (w2w (EL p wl)) < 2 ** 64` by (qspec_then `w2w (EL p wl)` assume_tac (GEN_ALL csz_le) >> fs[]) >>
   rpt (CHANGED_TAC (fs (pss2 @ lss @ [lo_n2w, ls_n2w, csz_mod])) ORELSE IF_CASES_TAC ORELSE call_tac2 [call_csize, call_cmd_ok_asg] (pss2 @ lss)) >>
   simp[dpre_def, rich_listTheory.DROP_DROP_T] >> fs[panSemTheory.state_component_equality]) >>
  (qmatch_goalsub_abbrev_tac `evaluate (_, t with <|locals := lc1; clock := _|>)` >>
  first_x_assum (qspecl_then [`t with <|locals := lc1; clock := t.clock - 3|>`, `p + csz (w2w (EL p wl))`, `j + 1`] mp_tac) >>
  impl_tac >- (fs[Abbr `lc1`, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM, wcells_def] >> rpt conj_tac >> TRY (simp[word_add_n2w] >> NO_TAC) >> decide_tac) >>
  strip_tac >> qexists_tac `ck` >> qexists_tac `lc` >>
  Cases_on `dpre ilen m (DROP (p + csz (w2w (EL p wl))) wl)` >> fs[] >> rw[] >> fs[Abbr `lc1`, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> rw[] >> fs[]));

(* A command's words by its opcode: one goal an opcode, then one for the unknown ones. *)
val by_opcode = let fun go [] = all_tac
                      | go (k :: ks) = Cases_on [QUOTE ("h = " ^ Int.toString k ^ "w")] >| [asm_simp_tac (srw_ss()) [], asm_simp_tac (srw_ss()) [] >> go ks]
                in go [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] end;
val omap_cons = prove(``(?cs. (P /\ ?z. X = SOME z /\ cs = c :: z) /\ srcs_ok l cs) <=> (P /\ srcs_ok l [c]) /\ (?cs'. X = SOME cs' /\ srcs_ok l cs')``,
  Cases_on `X` >> simp[srcs_ok_def] >> metis_tac[]);
val dpre_dcmds = prove(``!m ws. (?cs. dcmds m ws = SOME cs /\ srcs_ok ilen cs) <=> dpre ilen m ws = SOME []``,
  (Induct >- (Cases >> simp[dcmds_def, dpre_def, srcs_ok_def])) >> (Cases >- simp[dcmds_def, dpre_def]) >> simp[dcmds_def, dpre_def] >> by_opcode >>
  simp ([csz_def, cvalid_def] @ w2w_lemmas) >> rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >> asm_rewrite_tac [omap_cons] >>
  simp[srcs_ok_def, image_ok_def, glyph_ok_def, max_side_def, max_rows_def, max_fixed_def] >> rw[EQ_IMP_THM] >> fs[]);
val dcmds_len = prove(``!n ws cs. dcmds n ws = SOME cs ==> LENGTH cs = n``,
  (Induct >- rw[dcmds_def]) >> simp[dcmds_def] >> Cases >> simp[] >> by_opcode >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> res_tac >> simp[]);
val decode_alt = prove(``decode wl =
   if 5 <= LENGTH wl /\ EL 0 wl = 1465009222w /\ EL 1 wl = 1w /\ EL 3 wl <> 0w /\ ~(2048w <+ EL 3 wl) /\ EL 4 wl <> 0w /\ ~(2048w <+ EL 4 wl)
   then OPTION_MAP (\cs. (w2n (EL 3 wl), w2n (EL 4 wl), cs)) (dcmds (w2n (EL 2 wl)) (DROP 5 wl)) else NONE``,
  `!x:word32. (w2n x = 1465009222 <=> x = 1465009222w) /\ (0 < w2n x <=> x <> 0w) /\ (w2n x <= 2048 <=> ~(2048w <+ x))`
     by (rw[WORD_NOT_LOWER, WORD_LS] >> Cases_on `x` >> fs[]) >>
  Cases_on `wl` >> simp[decode_def] >> Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >> Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  fs[magic_def, max_side_def]);

val ctl_def = Define `ctl (s : (64, 'ffi) panSem$state) k b N ilen <=>
  k IN s.memaddrs /\ k + 8w IN s.memaddrs /\ k + 24w IN s.memaddrs /\ k + 32w IN s.memaddrs /\ k + 40w IN s.memaddrs /\
  k + 48w IN s.memaddrs /\ s.memory k = Word b /\ s.memory (k + 8w) = Word (n2w N) /\ s.memory (k + 48w) = Word (n2w ilen)`;
val w2w_more = map blastLib.BBLAST_PROVE [
  ``((w2w (x:word32) : word64) = 0w) = (x = 0w)``,
  ``((w2w (x:word32) : word64) = 1465009222w) = (x = 1465009222w)``];
val dpre_len = prove(``!m ws rest. dpre ilen m ws = SOME rest ==> LENGTH rest <= LENGTH ws``,
  Induct >> Cases_on `ws` >> rw[dpre_def] >> res_tac >> fs[]);
val check_thm = prove(``s.locals = FEMPTY |+ («k», ValWord k) /\ core_in s.code /\ ctl s k b (LENGTH wl) ilen /\ wcells s b wl /\
   LENGTH wl < 2 ** 58 /\ ilen < 18446744073709551616 /\ 3 * LENGTH wl < s.clock ==>
   ?r ck M'. evaluate (check_body, s) = (SOME (Return (ValWord r)), s with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
     case decode wl of
       NONE => r <> 0w /\ M' = s.memory
     | SOME (w, h, cs) =>
         if srcs_ok ilen cs then r = 0w /\
           M' = (k + 40w =+ Word (n2w (LENGTH cs))) ((k + 32w =+ Word (n2w h)) ((k + 24w =+ Word (n2w w)) s.memory))
         else r <> 0w /\ M' = s.memory``,
  (strip_tac >> fs[ctl_def] >> once_rewrite_tac[decode_alt] >> simp[check_body_def] >>
  `LENGTH wl < 2 ** 64` by fs[] >>
  Cases_on `LENGTH wl < 5` >- (rpt (CHANGED_TAC (fs (pss2 @ lss @ [lo_n2w, ls_n2w])) ORELSE IF_CASES_TAC) >> fs[panSemTheory.state_component_equality])) >>
  (map_every (fn q => qpat_assum `wcells _ _ _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC q o REWRITE_RULE [wcells_def])) [`0`, `1`, `2`, `3`, `4`] >>
  rpt (CHANGED_TAC (fs (pss2 @ [shl3, dec_clock_def, word_add_n2w, mem_load_def, lo_n2w, ls_n2w] @ w2w_lemmas @ w2w_more)) ORELSE IF_CASES_TAC) >>
  fs[panSemTheory.state_component_equality]) >>
  (qmatch_goalsub_abbrev_tac `evaluate (While _ _, st)` >>
  qspecl_then [`w2n (EL 2 wl)`, `st`, `5`, `0`] mp_tac loop_correct >>
  impl_tac >- (fs[Abbr `st`, FLOOKUP_UPDATE, wcells_def, w2w_def] >> assume_tac (Q.SPEC `EL 2 wl` (INST_TYPE [alpha |-> ``:32``] w2n_lt)) >> fs[]) >>
  strip_tac) >>
  (qspecl_then [`w2n (EL 2 wl)`, `DROP 5 wl`] assume_tac (Q.GEN `ilen` dpre_dcmds |> Q.SPEC `ilen`) >>
  Cases_on `dpre ilen (w2n (EL 2 wl)) (DROP 5 wl)` >> fs[] >>
  Cases_on `dcmds (w2n (EL 2 wl)) (DROP 5 wl)` >> fs[] >> TRY (Cases_on `srcs_ok ilen x'`) >> fs[] >>
  TRY (drule dpre_len >> strip_tac) >> TRY (drule dcmds_len >> strip_tac) >>
  TRY (map_every (fn v => qpat_assum `!x. _ ==> FLOOKUP lc x = _` (assume_tac o SIMP_RULE (srw_ss()) [Abbr `st`, FLOOKUP_UPDATE] o Q.SPEC v))
         [`«w»`, `«h»`, `«count»`, `«k»`, `«n»`]) >>
  fs[Abbr `st`] >>
  rpt (CHANGED_TAC (fs (pss2 @ [mem_store_def, mem_stores_def, flatten_def, FLOOKUP_UPDATE])) ORELSE IF_CASES_TAC) >>
  fs[panSemTheory.state_component_equality, w2w_def] >> TRY (Cases_on `x` >> fs[] >> NO_TAC)));

(* ---- begin ---- *)
val begin_correct = prove(``s.locals = FEMPTY |+ («k», ValWord k) /\
   k IN s.memaddrs /\ k + 8w IN s.memaddrs /\ k + 16w IN s.memaddrs /\ k + 24w IN s.memaddrs /\ k + 40w IN s.memaddrs /\
   s.memory k = Word b /\ s.memory (k + 8w) = Word (n2w room) /\ s.memory (k + 16w) = Word (n2w w) /\ s.memory (k + 24w) = Word (n2w h) /\
   room < 2 ** 64 /\ w < 2 ** 64 /\ h < 2 ** 64 /\ (5 <= room ==> !q. q < 5 ==> b + n2w (8 * q) IN s.memaddrs) ==>
   ?r M'. evaluate (begin_body, s) = (SOME (Return (ValWord r)), s with <|locals := FEMPTY; memory := M'|>) /\
     if 0 < w /\ w <= 2048 /\ 0 < h /\ h <= 2048 /\ 5 <= room then
       r = 0w /\ M' = (k + 40w =+ Word 5w) ((b + 32w =+ Word (n2w h)) ((b + 24w =+ Word (n2w w)) ((b + 16w =+ Word 0w)
                        ((b + 8w =+ Word 1w) ((b =+ Word 1465009222w) s.memory)))))
     else r <> 0w /\ M' = s.memory``,
  strip_tac >> simp[begin_body_def] >>
  `n2w w = (0w : word64) <=> w = 0` by fs[] >> `n2w h = (0w : word64) <=> h = 0` by fs[] >>
  Cases_on `0 < w /\ w <= 2048 /\ 0 < h /\ h <= 2048 /\ 5 <= room` >> fs[] >>
  TRY (qpat_x_assum `!q. _` (fn th => map_every (fn q => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC q th))) [`0`, `1`, `2`, `3`, `4`])) >>
  rpt (CHANGED_TAC (fs (pss2 @ [mem_store_def, mem_stores_def, flatten_def, lo_n2w, ls_n2w, word_lo_n2w])) ORELSE IF_CASES_TAC) >>
  fs[panSemTheory.state_component_equality] >> rfs[] >> fs[]);

val csz_cases = prove(``csz (w2w (oc:word32)) <> 0 ==> (oc = 1w /\ csz (w2w oc) = 2) \/ (oc = 2w /\ csz (w2w oc) = 6) \/ (oc = 3w /\ csz (w2w oc) = 8) \/ (oc = 4w /\ csz (w2w oc) = 2) \/ (oc = 5w /\ csz (w2w oc) = 15) \/ (oc = 6w /\ csz (w2w oc) = 10) \/ (oc = 7w /\ csz (w2w oc) = 10) \/ (oc = 8w /\ csz (w2w oc) = 5) \/ (oc = 9w /\ csz (w2w oc) = 8) \/ (oc = 10w /\ csz (w2w oc) = 2)``,
  rw[csz_def] >> fs w2w_lemmas);

val w2w_inc = prove(``w2n (x:word32) + 1 < 2 ** 32 ==> (w2w x : word64) + 1w = w2w (x + 1w)``,
  Cases_on `x` >> fs[w2w_def, word_add_n2w]);


(* ---- The encoder writes what decode accepts ---- *)
val dc1_def = Define `
  dc1 (ws : word32 list) =
    case ws of
      [] => NONE
    | op :: ws =>
      if op = 1w then (case ws of c :: ws => if premul c then SOME (Clear c, ws) else NONE | _ => NONE)
      else if op = 2w then
        (case ws of
           x0 :: y0 :: x1 :: y1 :: c :: ws =>
             if premul c /\ w2n x0 <= max_side /\ w2n y0 <= max_side /\ w2n x1 <= max_side /\ w2n y1 <= max_side then
               SOME (Rect (w2n x0) (w2n y0) (w2n x1) (w2n y1) c, ws)
             else NONE
         | _ => NONE)
      else if op = 3w then
        (case ws of
           x0 :: y0 :: x1 :: y1 :: x2 :: y2 :: c :: ws =>
             if premul c /\ EVERY (\v. w2n v < max_fixed) [x0; y0; x1; y1; x2; y2] then
               SOME (Tri (w2n x0) (w2n y0) (w2n x1) (w2n y1) (w2n x2) (w2n y2) c, ws)
             else NONE
         | _ => NONE)
      else if op = 4w then (case ws of m :: ws => if w2n m <= 1 then SOME (Blend (w2n m), ws) else NONE | _ => NONE)
      else if op = 5w then
        (case ws of
           off :: iw :: ih :: st :: dx0 :: dy0 :: dx1 :: dy1 :: sx0 :: sy0 :: sx1 :: sy1 :: f :: opa :: ws =>
             if image_ok (w2n iw) (w2n ih) (w2n st) (w2n dx0) (w2n dy0) (w2n dx1) (w2n dy1) (w2n sx0) (w2n sy0) (w2n sx1) (w2n sy1)
                  (w2n f) (w2n opa) then
               SOME (Image (w2n off) (w2n iw) (w2n ih) (w2n st) (w2n dx0) (w2n dy0) (w2n dx1) (w2n dy1)
                       (w2n sx0) (w2n sy0) (w2n sx1) (w2n sy1) (w2n f) (w2n opa), ws)
             else NONE
         | _ => NONE)
      else if op = 6w then
        (case ws of
           off :: st :: gx :: gy :: gw :: gh :: dx :: dy :: c :: ws =>
             if premul c /\ glyph_ok (w2n st) (w2n gx) (w2n gy) (w2n gw) (w2n gh) (w2n dx) (w2n dy) then
               SOME (Glyph (w2n off) (w2n st) (w2n gx) (w2n gy) (w2n gw) (w2n gh) (w2n dx) (w2n dy) c, ws)
             else NONE
         | _ => NONE)
      else if op = 7w then
        (case ws of
           k :: off :: m :: a :: b :: c :: d :: toff :: tn :: ws =>
             if paint_ok (w2n k) (w2n off) (w2n m) (w2n a) (w2n b) (w2n c) (w2n d) (w2n toff) (w2n tn) then
               SOME (Paint (w2n k) (w2n off) (w2n m) (w2n a) (w2n b) (w2n c) (w2n d) (w2n toff) (w2n tn), ws)
             else NONE
         | _ => NONE)
      else if op = 8w then
        (case ws of
           x0 :: y0 :: x1 :: y1 :: ws =>
             if w2n x0 <= max_side /\ w2n y0 <= max_side /\ w2n x1 <= max_side /\ w2n y1 <= max_side then
               SOME (Clip (w2n x0) (w2n y0) (w2n x1) (w2n y1), ws)
             else NONE
         | _ => NONE)
      else if op = 9w then
        (case ws of
           m :: x0 :: y0 :: x1 :: y1 :: x2 :: y2 :: ws =>
             if w2n m <= 1 /\ EVERY (\v. w2n v < max_fixed) [x0; y0; x1; y1; x2; y2] then
               SOME (Cover (w2n m) (w2n x0) (w2n y0) (w2n x1) (w2n y1) (w2n x2) (w2n y2), ws)
             else NONE
         | _ => NONE)
      else if op = 10w then (case ws of c :: ws => if premul c then SOME (Shape c, ws) else NONE | _ => NONE)
      else NONE`;
val dcmds_dc1 = prove(``dcmds (SUC n) ws = case dc1 ws of NONE => NONE | SOME (c, rest) => OPTION_MAP (CONS c) (dcmds n rest)``,
  simp[dcmds_def, dc1_def] >> Cases_on `ws` >> simp[] >> by_opcode >> rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []));
val dc1_app = prove(``dc1 ws = SOME (c, rest) ==> dc1 (ws ++ vs) = SOME (c, rest ++ vs)``,
  simp[dc1_def] >> Cases_on `ws` >> simp[] >> by_opcode >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp[]);
val dcmds_app = prove(``!n ws cs m vs ds. dcmds n ws = SOME cs /\ dcmds m vs = SOME ds ==> dcmds (n + m) (ws ++ vs) = SOME (cs ++ ds)``,
  Induct >- (rw[dcmds_def] >> simp[]) >>
  rpt gen_tac >> simp[dcmds_dc1, ADD_CLAUSES] >> Cases_on `dc1 ws` >> simp[] >> rename1 `dc1 ws = SOME p` >> Cases_on `p` >> simp[] >>
  strip_tac >> drule dc1_app >> simp[] >> disch_then kall_tac >> rw[] >> res_tac >> fs[] >> metis_tac[arithmeticTheory.ADD_COMM]);
val dcmds1 = REWRITE_RULE [GSYM arithmeticTheory.ONE] (Q.SPEC `0` (CONJUNCT2 dcmds_def));
val dcmds_one = prove(``0 < csz (w2w oc) /\ LENGTH args = 14 /\ cvalid ilen oc args ==> ?c. dcmds (SUC 0) (TAKE (csz (w2w oc)) (oc :: args)) = SOME [c]``,
  strip_tac >> `csz (w2w oc) <> 0` by decide_tac >> drule csz_cases >> strip_tac >> fs[LENGTH_EQ_NUM_compute] >> rw[] >>
  fs[cvalid_def, dcmds1, dcmds_def, max_side_def, max_fixed_def, image_ok_def, glyph_ok_def, max_rows_def]);
val emit_decode = prove(``decode wl = SOME (w, h, cs) /\ 0 < csz (w2w oc) /\ LENGTH args = 14 /\ cvalid ilen oc args /\ w2n (EL 2 wl) + 1 < 2 ** 32 ==>
   ?c. decode (LUPDATE (EL 2 wl + 1w) 2 wl ++ TAKE (csz (w2w oc)) (oc :: args)) = SOME (w, h, cs ++ [c])``,
  strip_tac >> drule_all dcmds_one >> strip_tac >> qexists_tac `c` >>
  qpat_x_assum `decode _ = _` mp_tac >> once_rewrite_tac[decode_alt] >>
  `LENGTH wl < LENGTH wl + 1` by decide_tac >>
  simp[rich_listTheory.EL_APPEND1, EL_LUPDATE] >> strip_tac >>
  `w2n (EL 2 wl + 1w) = w2n (EL 2 wl) + 1` by (Cases_on `EL 2 wl` >> fs[word_add_n2w]) >>
  `DROP 5 (LUPDATE (EL 2 wl + 1w) 2 wl) = DROP 5 wl` by rw[LIST_EQ_REWRITE, rich_listTheory.EL_DROP, EL_LUPDATE] >>
  `!l. DROP 5 (LUPDATE (EL 2 wl + 1w) 2 wl ++ l) = DROP 5 wl ++ l` by simp[rich_listTheory.DROP_APPEND1] >>
  fs[] >> irule dcmds_app >> fs[] >>
  `TAKE (csz (w2w oc)) (oc::args) = oc :: TAKE (csz (w2w oc) - 1) args` by (Cases_on `csz (w2w oc)` >> fs[]) >> fs[]);

val begin_decode = prove(``0 < w /\ w <= 2048 /\ 0 < h /\ h <= 2048 ==>
   decode [1465009222w; 1w; 0w; n2w w; n2w h] = SOME (w, h, [])``,
  rw[decode_def, magic_def, max_side_def, dcmds_def]);

(* ---- What is exported ---- *)

Theorem csize_correct = csize_correct;
Theorem cmd_ok_correct = cmd_ok_correct;
Theorem dcmds_dpre = dpre_dcmds;
Theorem check_loop_correct = loop_correct;
Theorem check_correct = check_thm;
Theorem begin_correct = begin_correct;
Theorem begin_decode = begin_decode;
Theorem emit_decode = emit_decode;
Theorem encode_check = CONJ begin_decode emit_decode;

(* For fdEmit *)
Theorem call_csize = call_csize;
Theorem call_cmd_ok = call_cmd_ok;
Theorem csz_cases = csz_cases;
Theorem csz_le = csz_le;
Theorem w2w_inc = w2w_inc;
Theorem shl3 = shl3;
Theorem lo_n2w = lo_n2w;
Theorem ls_n2w = ls_n2w;
Theorem csz_mod = csz_mod;
