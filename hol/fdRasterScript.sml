(* The raster kernel against the specification: one thread of it, run to its end, leaves its pixel as draw says; and so, with
   fdRun's barrier_free_dispatch, a dispatch of it draws the command buffer's image. *)
Theory fdRaster
Ancestors
  gpuMachine gpuSweep fdSpec fdKernel fdRun list rich_list arithmetic integer_word
Libs
  wordsLib blastLib intLib

(* ---- Words: bytes, shifts and source-over ---- *)

val A1 = prove(``(x:word32) >>> k = n2w (w2n x DIV 2 ** k)``,
  ONCE_REWRITE_TAC [GSYM wordsTheory.w2n_11] >> REWRITE_TAC [wordsTheory.w2n_lsr, wordsTheory.w2n_n2w] >>
  CONV_TAC SYM_CONV >> irule LESS_MOD >> irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n x` >>
  REWRITE_TAC [wordsTheory.w2n_lt] >> irule DIV_LESS_EQ >> simp[]);
val A2 = prove(``(n2w a : word32) && 255w = n2w (a MOD 256)``,
  `(255w:word32) = n2w (2 ** 8 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[wordsTheory.WORD_AND_EXP_SUB1] >> EVAL_TAC);
val chan_w = prove(``((x:word32) >>> (8 * i)) && 255w = n2w (chan x i)``, rewrite_tac[A1, A2, chan_def]);
val chan_ws = map (fn i => SIMP_RULE std_ss [] (Q.SPEC i (Q.GEN `i` chan_w))) [`0`, `1`, `2`, `3`];
val sa_w = prove(``(x:word32) >>> 24 = n2w (chan x 3)``,
  rewrite_tac[A1, chan_def] >> CONV_TAC (DEPTH_CONV reduceLib.MUL_CONV) >> AP_TERM_TAC >> CONV_TAC SYM_CONV >> irule LESS_MOD >>
  qspec_then `x` mp_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> simp[DIV_LT_X]);
val ors = map (fn k => blastLib.BBLAST_PROVE (Term [QUOTE ("(x:word32) <+ " ^ k ^ "w /\\ y <+ 256w ==> (x || (y << " ^ Int.toString (case k of "256" => 8 | "65536" => 16 | _ => 24) ^ ") = x + (y << " ^ Int.toString (case k of "256" => 8 | "65536" => 16 | _ => 24) ^ "))")])) ["256", "65536", "16777216"];
val chan_lt = prove(``chan x i < 256``, simp[chan_def]);
(* one channel *)
val ch = prove(``a <= s /\ b < 256 /\ s < 256 ==>
   n2w a + udiv (n2w b * (255w - n2w s) + 127w) (255w : word32) = n2w (a + (b * (255 - s) + 127) DIV 255) /\
   a + (b * (255 - s) + 127) DIV 255 < 256``,
  strip_tac >> `b * (255 - s) <= 255 * (255 - s)` by simp[] >>
  `(b * (255 - s) + 127) DIV 255 <= 255 - s` by (simp[DIV_LE_X] >> decide_tac) >>
  `255w - n2w s = (n2w (255 - s) : word32)` by simp[wordsTheory.n2w_sub] >>
  `b * (255 - s) + 127 < 4294967296` by decide_tac >>
  simp[udiv_def, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w, wordsTheory.word_div_def] >> decide_tac);

val lo_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <+ n2w b <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val lsl_w = prove(``k < 32 ==> ((n2w a : word32) << k = n2w (a * 2 ** k))``, simp[wordsTheory.word_lsl_n2w]);
val pack = prove(``v0 < 256 /\ v1 < 256 /\ v2 < 256 /\ v3 < 256 ==>
   ((((0w || (n2w v0 << 0)) || (n2w v1 << 8)) || (n2w v2 << 16)) || (n2w v3 << 24) =
    (n2w (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) : word32))``,
  strip_tac >> rewrite_tac[wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO] >>
  qspecl_then [`n2w v0`, `n2w v1`] mp_tac (Q.GENL [`x`, `y`] (List.nth (ors, 0))) >> (impl_tac >- simp[lo_w]) >> disch_then SUBST1_TAC >>
  rewrite_tac[lsl_w |> Q.INST [`k` |-> `8`] |> SIMP_RULE std_ss [], wordsTheory.word_add_n2w] >>
  qspecl_then [`n2w (v0 + v1 * 256)`, `n2w v2`] mp_tac (Q.GENL [`x`, `y`] (List.nth (ors, 1))) >> (impl_tac >- simp[lo_w]) >> disch_then SUBST1_TAC >>
  rewrite_tac[lsl_w |> Q.INST [`k` |-> `16`] |> SIMP_RULE std_ss [], wordsTheory.word_add_n2w] >>
  qspecl_then [`n2w (v0 + v1 * 256 + v2 * 65536)`, `n2w v3`] mp_tac (Q.GENL [`x`, `y`] (List.nth (ors, 2))) >> (impl_tac >- simp[lo_w]) >>
  disch_then SUBST1_TAC >> rewrite_tac[lsl_w |> Q.INST [`k` |-> `24`] |> SIMP_RULE std_ss [], wordsTheory.word_add_n2w] >>
  AP_TERM_TAC >> decide_tac);
val over_word = prove(``premul c ==>
  (((0w || (((c >>> 0 && 255w) + udiv ((d >>> 0 && 255w) * (255w - c >>> 24) + 127w) 255w) << 0)) ||
     (((c >>> 8 && 255w) + udiv ((d >>> 8 && 255w) * (255w - c >>> 24) + 127w) 255w) << 8)) ||
    (((c >>> 16 && 255w) + udiv ((d >>> 16 && 255w) * (255w - c >>> 24) + 127w) 255w) << 16)) ||
   (((c >>> 24 && 255w) + udiv ((d >>> 24 && 255w) * (255w - c >>> 24) + 127w) 255w) << 24) = over c d``,
  rewrite_tac[premul_def] >> strip_tac >> rewrite_tac (sa_w :: chan_ws) >>
  map_every (fn i => qspecl_then [`chan c ` @ i, `chan c 3`, `chan d ` @ i] mp_tac (Q.GENL [`a`, `s`, `b`] ch) >>
                     (impl_tac >- simp[chan_lt]) >> strip_tac >> pop_assum mp_tac >> pop_assum SUBST1_TAC >> strip_tac)
            [[QUOTE "0"], [QUOTE "1"], [QUOTE "2"], [QUOTE "3"]] >>
  qmatch_goalsub_abbrev_tac `n2w x0 << 0` >> qmatch_goalsub_abbrev_tac `n2w x1 << 8` >>
  qmatch_goalsub_abbrev_tac `n2w x2 << 16` >> qmatch_goalsub_abbrev_tac `n2w x3 << 24` >>
  qspecl_then [`x0`, `x1`, `x2`, `x3`] mp_tac (Q.GENL [`v0`, `v1`, `v2`, `v3`] pack) >> (impl_tac >- fs[]) >> disch_then SUBST1_TAC >>
  simp[over_def, Abbr `x0`, Abbr `x1`, Abbr `x2`, Abbr `x3`]);

Theorem over_word = over_word;

(* Running a part of the kernel symbolically: the thread's registers updated in order, ground arithmetic on numbers evaluated, and no
   word normalised, so that the words stay as the kernel writes them. *)
val evc = TOP_DEPTH_CONV (fn t => if is_comb t andalso null (free_vars t) andalso
                                      (type_of t = ``:num`` orelse type_of t = ``:bool``) andalso
                                      not (numSyntax.is_numeral t) then CHANGED_CONV EVAL t else NO_CONV t);
val kss = std_ss ++ simpLib.rewrites (#rewrs (TypeBase.simpls_of ``:thread``));
val run_rw = [bexec_def, eval_def, binop_def, setreg_def, combinTheory.APPLY_UPDATE_THM, gpuMachineTheory.thread_component_equality,
              LET_THM, pairTheory.UNCURRY_DEF];

val run_rw2 = b2w_def :: wordsTheory.n2w_11 :: run_rw;

(* ---- The kernel's parts ---- *)

val paint_run = prove(``premul c /\ th.regs 0 = c /\ th.regs 4 = n2w mode /\ mode <= 1 ==>
  ?r'. bexec rk_paint env th m = (th with regs := r', m) /\ r' 3 = paint mode c (th.regs 3) /\
       !r. r <> 1 /\ r <> 2 /\ r <> 3 ==> r' r = th.regs r``,
  strip_tac >> `mode = 0 \/ mode = 1` by decide_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  simp_tac kss (rk_paint_def :: run_rw2) >> CONV_TAC evc >> asm_simp_tac kss [paint_def] >> CONV_TAC evc >> simp_tac kss [] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >> simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >>
  TRY (qpat_x_assum `premul _` (fn th => rewrite_tac [MATCH_MP over_word th])) >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]);

(* Buffer 0 holds the command words, each of them memory. *)
val cmdbuf_def = Define `cmdbuf env (m : aloc -> word32) (cw : word32 list) <=>
  0 < LENGTH env.handles /\ env.sizes (EL 0 env.handles) = LENGTH cw /\ LENGTH cw < 4294967296 /\
  !i. i < LENGTH cw ==> m (G (EL 0 env.handles) i) = EL i cw`;
val load_cmd = prove(``cmdbuf env m cw /\ j < LENGTH cw ==>
   (!th. resolve env th (Buf 0) (w2n (n2w j : word32)) = SOME (G (EL 0 env.handles) j)) /\ m (G (EL 0 env.handles) j) = EL j cw``,
  rw[cmdbuf_def, resolve_def] >> `j < 4294967296` by decide_tac >> simp[]);
val clear_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 2 <= LENGTH cw ==>
  ?r'. bexec rk_clear env th m = (th with regs := r', m) /\ r' 3 = EL (pc + 1) cw /\ r' 5 = n2w (pc + 2) /\
       !r. r <> 0 /\ r <> 3 /\ r <> 5 ==> r' r = th.regs r``,
  strip_tac >> `pc + 1 < LENGTH cw` by decide_tac >> drule_all load_cmd >> strip_tac >>
  asm_simp_tac kss (rk_clear_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >> simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >>
  asm_simp_tac kss [wordsTheory.word_add_n2w]);
val blend_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 2 <= LENGTH cw ==>
  ?r'. bexec rk_blend env th m = (th with regs := r', m) /\ r' 4 = EL (pc + 1) cw /\ r' 5 = n2w (pc + 2) /\
       !r. r <> 4 /\ r <> 5 ==> r' r = th.regs r``,
  strip_tac >> `pc + 1 < LENGTH cw` by decide_tac >> drule_all load_cmd >> strip_tac >>
  asm_simp_tac kss (rk_blend_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >> simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >>
  asm_simp_tac kss [wordsTheory.word_add_n2w]);
val b2w_and = prove(``(b2w a && b2w b) = b2w (a /\ b)``, Cases_on `a` >> Cases_on `b` >> rewrite_tac[b2w_def] >> EVAL_TAC);
val b2w_ne = prove(``(b2w a <> 0w) = a``, rw[b2w_def]);
val ls_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <=+ n2w b <=> a <= b)``, simp[wordsTheory.word_ls_n2w]);
val lo_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <+ n2w b <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val if_and = prove(``((if a then 1w else 0w) && (if b then 1w else 0w) : word32) = if a /\ b then 1w else 0w``,
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC);
val if_ne = prove(``((if a then 1w else 0w : word32) <> 0w) = a``, Cases_on `a` >> EVAL_TAC);

val rect_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 6 <= LENGTH cw /\
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ px < 2048 /\ py < 2048 /\ th.regs 4 = n2w mode /\ mode <= 1 /\
    EL (pc + 1) cw = n2w x0 /\ EL (pc + 2) cw = n2w y0 /\ EL (pc + 3) cw = n2w x1 /\ EL (pc + 4) cw = n2w y1 /\
    x0 <= 2048 /\ y0 <= 2048 /\ x1 <= 2048 /\ y1 <= 2048 /\ premul (EL (pc + 5) cw) ==>
  ?r'. bexec rk_rect env th m = (th with regs := r', m) /\
       r' 3 = (if x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1 then paint mode (EL (pc + 5) cw) (th.regs 3) else th.regs 3) /\
       r' 5 = n2w (pc + 6) /\ !r. r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 /\ r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`, `pc + 5`] >>
  asm_simp_tac kss (rk_rect_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, b2w_and, b2w_ne, ls_w, lo_w] >>
  `x0 < 4294967296 /\ y0 < 4294967296 /\ x1 < 4294967296 /\ y1 < 4294967296 /\ px < 4294967296 /\ py < 4294967296` by decide_tac >>
  asm_simp_tac kss [if_and, if_ne, ls_w, lo_w] >> rewrite_tac [GSYM CONJ_ASSOC] >>
  Cases_on `x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1` >> asm_simp_tac kss []
  >- (qmatch_goalsub_abbrev_tac `bexec rk_paint env TH m` >>
      qspecl_then [`EL (pc + 5) cw`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
      (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
      asm_simp_tac kss [Abbr `TH`] >>
      qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
      asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w]) >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w]);

(* ---- Triangles: the edge functions in words are the specification's in integers ---- *)

val i2w_sub = prove(``(i2w a - i2w b : 'a word) = i2w (a - b)``,
  `a = (a - b) + b` by intLib.ARITH_TAC >> pop_assum (fn th => CONV_TAC (LAND_CONV (LAND_CONV (REWRITE_CONV [Once th])))) >>
  rewrite_tac[GSYM integer_wordTheory.word_i2w_add, wordsTheory.WORD_ADD_SUB]);
val prod_bound = prove(``ABS (x:int) <= 32767 /\ ABS y <= 32767 ==> ABS (x * y) <= 1073676289``,
  rw[GSYM integerTheory.INT_ABS_MUL] >>
  `?n. ABS x = &n` by metis_tac[integerTheory.INT_ABS_POS, integerTheory.NUM_POSINT_EXISTS] >>
  `?k. ABS y = &k` by metis_tac[integerTheory.INT_ABS_POS, integerTheory.NUM_POSINT_EXISTS] >>
  fs[integerTheory.INT_MUL, integerTheory.INT_LE] >>
  `n * k <= 32767 * 32767` by (irule LESS_MONO_MULT2 >> simp[]) >> fs[]);
val in_range = prove(``ABS (i:int) <= 2147352578 ==> INT_MIN (:32) <= i /\ i <= INT_MAX (:32)``,
  rw[wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def] >> intLib.ARITH_TAC);
val wlt = prove(``INT_MIN (:32) <= a /\ a <= INT_MAX (:32) /\ INT_MIN (:32) <= b /\ b <= INT_MAX (:32) ==>
   ((i2w a : word32) < i2w b <=> a < b) /\ ((i2w a : word32) <= i2w b <=> a <= b) /\ ((i2w a : word32) = i2w b <=> a = b)``,
  strip_tac >> rw[integer_wordTheory.WORD_LTi, integer_wordTheory.WORD_LEi, integer_wordTheory.w2i_i2w] >>
  eq_tac >> rw[] >> metis_tac[INST_TYPE [alpha |-> ``:32``] integer_wordTheory.w2i_i2w]);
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

val run_rw3 = wordsTheory.n2w_11 :: run_rw;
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
val nopaint = qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w];
val dopaint = qspecl_then [`EL (pc + 7) cw`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  asm_simp_tac kss [Abbr `TH`] >> nopaint;
val fin = `edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) = E` by fs[markerTheory.Abbrev_def] >>
  `(0 < E) = (~(E < 0) /\ E <> 0)` by intLib.ARITH_TAC >>
  rewrite_tac [covers_def, LET_THM] >> BETA_TAC >> asm_rewrite_tac [GSYM CONJ_ASSOC] >>
  TRY (IF_CASES_TAC >> asm_rewrite_tac [] >> simp_tac kss [] >>
       TRY (qmatch_goalsub_abbrev_tac `bexec rk_paint env TH _` >> dopaint >> NO_TAC)) >>
  simp_tac kss [] >> nopaint;
val tri_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 8 <= LENGTH cw /\
    th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ px < 2048 /\ py < 2048 /\ th.regs 4 = n2w mode /\ mode <= 1 /\
    EL (pc + 1) cw = n2w x0 /\ EL (pc + 2) cw = n2w y0 /\ EL (pc + 3) cw = n2w x1 /\ EL (pc + 4) cw = n2w y1 /\
    EL (pc + 5) cw = n2w x2 /\ EL (pc + 6) cw = n2w y2 /\
    x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 /\ premul (EL (pc + 7) cw) ==>
  ?r'. bexec rk_tri env th m = (th with regs := r', m) /\
       r' 3 = (if covers (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) px py then paint mode (EL (pc + 7) cw) (th.regs 3) else th.regs 3) /\
       r' 5 = n2w (pc + 8) /\
       !r. r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 /\ r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 /\ r <> 12 /\ r <> 13 /\
           r <> 14 /\ r <> 15 ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`, `pc + 5`, `pc + 6`, `pc + 7`] >>
  asm_simp_tac kss (rk_tri_def :: wordsTheory.word_add_n2w :: run_rw3) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  mp_tac area_w >> (impl_tac >- asm_rewrite_tac []) >> strip_tac >> asm_rewrite_tac [] >>
  qabbrev_tac `E = edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2)` >>
  mp_tac (Q.INST [`i` |-> `0`] in_range) >> (impl_tac >- intLib.ARITH_TAC) >> strip_tac >>
  `(i2w E <> (0w : word32) <=> E <> 0) /\ (i2w E < (0w : word32) <=> E < 0)`
    by (`(0w : word32) = i2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >> metis_tac[wlt]) >>
  asm_rewrite_tac [b2w_ne] >>
  `16 * px + 8 < 32768 /\ 16 * py + 8 < 32768` by decide_tac >>
  Cases_on `E = 0` >> asm_rewrite_tac [] >> simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
  TRY (Cases_on `E < 0` >> asm_rewrite_tac [] >> simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
       asm_simp_tac kss [inside_w] >> rewrite_tac [b2w_and, b2w_ne]) >>
  fin);

(* ---- One command ---- *)

val enc_def = Define `
  enc (Clear c) = [1w; c] /\
  enc (Rect x0 y0 x1 y1 c) = [2w; n2w x0; n2w y0; n2w x1; n2w y1; c] /\
  enc (Tri x0 y0 x1 y1 x2 y2 c) = [3w; n2w x0; n2w y0; n2w x1; n2w y1; n2w x2; n2w y2; c] /\
  enc (Blend m) = [4w; n2w m] : word32 list`;
val cmd_ok_def = Define `
  cmd_ok (Clear c) = premul c /\
  cmd_ok (Rect x0 y0 x1 y1 c) = (x0 <= 2048 /\ y0 <= 2048 /\ x1 <= 2048 /\ y1 <= 2048 /\ premul c) /\
  cmd_ok (Tri x0 y0 x1 y1 x2 y2 c) = (x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 /\ premul c) /\
  cmd_ok (Blend m) = (m <= 1)`;
val pixst_def = Define `
  pixst th px py pc p mode <=>
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\
    th.regs 5 = n2w pc /\ th.regs 3 = p /\ th.regs 4 = n2w mode`;
val cstep_mode = prove(``cmd_ok c /\ mode <= 1 ==> SND (cstep px py (p, mode) c) <= 1``,
  Cases_on `c` >> rw[cstep_def, cmd_ok_def]);
fun steptac part n =
  rewrite_tac [enc_def, cmd_ok_def, listTheory.LENGTH] >> CONV_TAC evc >> strip_tac >>
  map_every (fn k => qpat_assum `!i. i < _ ==> EL (pc + i) cw = _` (qspec_then [QUOTE (Int.toString k)] (assume_tac o SIMP_RULE (srw_ss()) [])))
    (List.tabulate (n, fn k => k)) >>
  mp_tac (Q.INST [`j` |-> `pc`] load_cmd) >> (impl_tac >- (asm_simp_tac std_ss [] >> decide_tac)) >> strip_tac >>
  qpat_x_assum `pixst _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [pixst_def]) >>
  asm_simp_tac kss (rk_step_def :: run_rw3) >> CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
  CONV_TAC evc >> simp_tac kss [];
fun steptac2 part =
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] part) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >> asm_simp_tac kss [Abbr `TH`] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, cstep_def, wordsTheory.word_add_n2w, pixst_def] >>
  rpt strip_tac >> qpat_x_assum `!r. r <> _ /\ _ ==> _` (qspec_then `r` mp_tac) >>
  (impl_tac >- decide_tac) >> `18 <> r` by decide_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM];
val step_clear = prove(``cmdbuf env m cw /\ pixst th px py pc p mode /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok (Clear col) /\
    pc + LENGTH (enc (Clear col)) <= LENGTH cw /\ (!i. i < LENGTH (enc (Clear col)) ==> EL (pc + i) cw = EL i (enc (Clear col))) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc (Clear col))) (FST (cstep px py (p, mode) (Clear col)))
           (SND (cstep px py (p, mode) (Clear col))) /\
         !r. 18 < r ==> r' r = th.regs r``,
  steptac clear_run 2 >> steptac2 clear_run);
val step_blend = prove(``cmdbuf env m cw /\ pixst th px py pc p mode /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok (Blend md) /\
    pc + LENGTH (enc (Blend md)) <= LENGTH cw /\ (!i. i < LENGTH (enc (Blend md)) ==> EL (pc + i) cw = EL i (enc (Blend md))) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc (Blend md))) (FST (cstep px py (p, mode) (Blend md)))
           (SND (cstep px py (p, mode) (Blend md))) /\
         !r. 18 < r ==> r' r = th.regs r``,
  steptac blend_run 2 >> steptac2 blend_run);
val step_rect = prove(``cmdbuf env m cw /\ pixst th px py pc p mode /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok (Rect x0 y0 x1 y1 col) /\
    pc + LENGTH (enc (Rect x0 y0 x1 y1 col)) <= LENGTH cw /\ (!i. i < LENGTH (enc (Rect x0 y0 x1 y1 col)) ==> EL (pc + i) cw = EL i (enc (Rect x0 y0 x1 y1 col))) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc (Rect x0 y0 x1 y1 col))) (FST (cstep px py (p, mode) (Rect x0 y0 x1 y1 col)))
           (SND (cstep px py (p, mode) (Rect x0 y0 x1 y1 col))) /\
         !r. 18 < r ==> r' r = th.regs r``,
  steptac rect_run 6 >> steptac2 rect_run);
val step_tri = prove(``cmdbuf env m cw /\ pixst th px py pc p mode /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok (Tri x0 y0 x1 y1 x2 y2 col) /\
    pc + LENGTH (enc (Tri x0 y0 x1 y1 x2 y2 col)) <= LENGTH cw /\ (!i. i < LENGTH (enc (Tri x0 y0 x1 y1 x2 y2 col)) ==> EL (pc + i) cw = EL i (enc (Tri x0 y0 x1 y1 x2 y2 col))) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc (Tri x0 y0 x1 y1 x2 y2 col))) (FST (cstep px py (p, mode) (Tri x0 y0 x1 y1 x2 y2 col)))
           (SND (cstep px py (p, mode) (Tri x0 y0 x1 y1 x2 y2 col))) /\
         !r. 18 < r ==> r' r = th.regs r``,
  steptac tri_run 8 >> steptac2 tri_run);

(* One step of the loop: the command at pc, whichever it is, done as the specification's cstep does it. *)
val step_run = prove(``cmdbuf env m cw /\ pixst th px py pc p mode /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok c /\
    pc + LENGTH (enc c) <= LENGTH cw /\ (!i. i < LENGTH (enc c) ==> EL (pc + i) cw = EL i (enc c)) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc c)) (FST (cstep px py (p, mode) c)) (SND (cstep px py (p, mode) c)) /\
         !r. 18 < r ==> r' r = th.regs r``,
  Cases_on `c` >> FIRST (map MATCH_ACCEPT_TAC [step_clear, step_blend, step_rect, step_tri]));

(* ---- The commands ---- *)

val cmds_at_def = Define `
  cmds_at cw pc [] = T /\
  cmds_at cw pc (c :: cs) = (cmd_ok c /\ pc + LENGTH (enc c) <= LENGTH cw /\
                             (!i. i < LENGTH (enc c) ==> EL (pc + i) cw = EL i (enc c)) /\
                             cmds_at cw (pc + LENGTH (enc c)) cs)`;
val clen_def = Define `clen cs = SUM (MAP (\c. LENGTH (enc c)) cs)`;
val pixst_setreg = prove(``r <> 3 /\ r <> 4 /\ r <> 5 /\ r <> 10 /\ r <> 11 /\ r <> 16 /\ r <> 17 ==>
   (pixst (setreg r v th) px py pc p mode <=> pixst th px py pc p mode)``,
  rw[pixst_def, setreg_def, combinTheory.APPLY_UPDATE_THM]);
val clen_cons = prove(``clen [] = 0 /\ clen (c :: cs) = LENGTH (enc c) + clen cs``, simp[clen_def]);
(* The loop: every command, in order, done as the specification's fold does it. *)
val loop_run = prove(``!cs pc p mode th i. cmdbuf env m cw /\ pixst th px py pc p mode /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\
    cmds_at cw pc cs ==>
    ?r'. liter 22 (\(th, m). bexec rk_step env th m) (LENGTH cs) i (th, m) = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + clen cs) (FST (FOLDL (cstep px py) (p, mode) cs))
           (SND (FOLDL (cstep px py) (p, mode) cs)) /\
         !r. 18 < r /\ r <> 22 ==> r' r = th.regs r``,
  Induct >- (rw[liter_def, clen_cons] >> qexists_tac `th.regs` >>
      `th with regs := th.regs = th` by simp[gpuMachineTheory.thread_component_equality] >> asm_rewrite_tac []) >>
  rpt gen_tac >> rewrite_tac [cmds_at_def, listTheory.LENGTH, liter_def, clen_cons, listTheory.FOLDL] >> strip_tac >>
  qabbrev_tac `th1 = setreg 22 (n2w i) th` >>
  `pixst th1 px py pc p mode` by simp[Abbr `th1`, pixst_setreg] >>
  qspecl_then [`th1`, `h`] mp_tac (Q.GENL [`th`, `c`] step_run) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC))) >>
  strip_tac >> simp_tac std_ss [] >> asm_rewrite_tac [] >>
  qabbrev_tac `st = cstep px py (p, mode) h` >>
  `SND st <= 1` by (simp[Abbr `st`] >> irule cstep_mode >> simp[]) >>
  first_x_assum (qspecl_then [`pc + LENGTH (enc h)`, `FST st`, `SND st`, `th1 with regs := r'`, `i + 1`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `th1 with <|regs := r''; regs := r'|> = th with regs := r''` by simp[Abbr `th1`, setreg_def, gpuMachineTheory.thread_component_equality] >>
  `pc + (LENGTH (enc h) + clen cs) = pc + LENGTH (enc h) + clen cs` by decide_tac >>
  qexists_tac `r''` >> fs[] >>
  rpt strip_tac >> res_tac >> fs[Abbr `th1`, setreg_def, combinTheory.APPLY_UPDATE_THM]);

(* What the specification's decoder accepts is commands, each well formed, encoded one after another. *)
val dcmds_cons = prove(``dcmds (SUC n) ws = SOME cs ==>
   ?c rest cs'. cs = c :: cs' /\ ws = enc c ++ rest /\ cmd_ok c /\ dcmds n rest = SOME cs'``,
  simp[dcmds_def] >> BasicProvers.EVERY_CASE_TAC >> rw[] >> fs[enc_def, cmd_ok_def, max_side_def, max_fixed_def]);
val dcmds_at = prove(``!n ws cs pc cw. dcmds n ws = SOME cs /\ (!i. i < LENGTH ws ==> EL (pc + i) cw = EL i ws) /\ pc + LENGTH ws <= LENGTH cw ==>
   cmds_at cw pc cs /\ LENGTH cs = n /\ clen cs = LENGTH ws``,
  Induct >- (rw[dcmds_def] >> fs[cmds_at_def, clen_cons]) >>
  rpt gen_tac >> strip_tac >> drule dcmds_cons >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  first_x_assum (qspecl_then [`rest`, `cs'`, `pc + LENGTH (enc c)`, `cw`] mp_tac) >>
  impl_tac >- (fs[] >> rw[] >> first_x_assum (qspec_then `LENGTH (enc c) + i` mp_tac) >> simp[rich_listTheory.EL_APPEND2]) >>
  strip_tac >> fs[cmds_at_def, clen_cons] >> rw[] >> TRY decide_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[rich_listTheory.EL_APPEND1]);

val el5 = prove(``EL (5 + i) (a::b::c::d::e::t) = EL i t``,
  `5 + i = SUC (SUC (SUC (SUC (SUC i))))` by decide_tac >> asm_rewrite_tac [listTheory.EL, listTheory.TL]);
val decode_facts = prove(``decode cw = SOME (w, h, cs) ==>
   5 <= LENGTH cw /\ EL 3 cw = n2w w /\ EL 4 cw = n2w h /\ 0 < w /\ w <= 2048 /\ 0 < h /\ h <= 2048 /\
   cmds_at cw 5 cs /\ 5 + clen cs = LENGTH cw``,
  simp[decode_def] >> BasicProvers.EVERY_CASE_TAC >> strip_tac >> fs[max_side_def] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >>
  qmatch_goalsub_abbrev_tac `cmds_at CW 5 cs` >> drule dcmds_at >> disch_then (qspecl_then [`5`, `CW`] mp_tac) >>
  simp_tac std_ss [Abbr `CW`, el5, listTheory.LENGTH] >> strip_tac >> simp[]);

(* ---- One thread ---- *)

val urem_n2w = prove(``0 < w /\ a < 4294967296 /\ w < 4294967296 ==> urem (n2w a) (n2w w : word32) = n2w (a MOD w)``,
  rw[urem_def, wordsTheory.word_mod_def] >> fs[]);
val udiv_n2w = prove(``0 < w /\ a < 4294967296 /\ w < 4294967296 ==> udiv (n2w a) (n2w w : word32) = n2w (a DIV w)``,
  rw[udiv_def, wordsTheory.word_div_def] >> fs[]);
(* One thread of the kernel, run to its end: its pixel, if it has one, as the specification draws it, and nothing else. *)
val raster_thread = prove(``cmdbuf env m cw /\ decode cw = SOME (w, h, cs) /\ env.bounds = [LENGTH cs] /\ 1 < LENGTH env.handles /\
   env.sizes (EL 1 env.handles) = w * h /\ th.tid = u /\ u < 4294967296 ==>
   SND (bexec raster env th m) =
     if u < w * h then (G (EL 1 env.handles) u =+ pixel cs (u MOD w) (u DIV w) (m (G (EL 1 env.handles) u))) m else m``,
  strip_tac >> drule decode_facts >> strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac) [`3`, `4`] >>
  `w * h <= 2048 * 2048` by (irule LESS_MONO_MULT2 >> simp[]) >>
  `w * h < 4294967296 /\ w < 4294967296 /\ h < 4294967296` by decide_tac >>
  asm_simp_tac kss (raster_def :: run_rw3) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_mul_n2w, lo_w] >>
  rewrite_tac [b2w_ne] >> Cases_on `u < w * h` >> asm_rewrite_tac [] >> TRY (simp_tac kss [] >> NO_TAC) >>
  `u MOD w < w /\ u DIV w < h` by (simp[arithmeticTheory.DIV_LT_X] >> fs[]) >>
  `u MOD w < 2048 /\ u DIV w < 2048` by decide_tac >>
  asm_simp_tac kss [urem_n2w, udiv_n2w, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >>
  `!th. resolve env (th:thread) (Buf 1) (w2n (n2w u : word32)) = SOME (G (EL 1 env.handles) u)` by simp[resolve_def] >>
  asm_simp_tac kss [] >>
  `bound env 0 = LENGTH cs` by simp[bound_def] >>
  asm_rewrite_tac [] >>
  qmatch_goalsub_abbrev_tac `liter 22 _ _ 0 (TH, m)` >>
  qspecl_then [`cs`, `5`, `m (G (EL 1 env.handles) u)`, `0`, `TH`, `0`]  mp_tac
    (Q.INST [`px` |-> `u MOD w`, `py` |-> `u DIV w`] loop_run) >>
  impl_tac >- (simp[Abbr `TH`, pixst_def, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  asm_simp_tac kss [] >>
  `r' 19 = n2w u /\ r' 3 = pixel cs (u MOD w) (u DIV w) (m (G (EL 1 env.handles) u))` by
     (fs[pixst_def, pixel_def] >> first_x_assum (qspec_then `19` mp_tac) >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  asm_simp_tac kss [] >> `TH.regs 19 = n2w u` by simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> asm_simp_tac kss []);

(* ---- The dispatch ---- *)

val raster_bf = prove(``barrier_free raster``, EVAL_TAC);

(* Every thread keeps the invariant: commands as they were, the image drawn below the thread, and nothing else touched. *)
val raster_runs = prove(``decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ hc < LENGTH bufs /\ hi < LENGTH bufs /\ hc <> hi /\
   EL hc bufs = cw /\ LENGTH (EL hi bufs) = w * h /\ N < 4294967296 /\
   env.handles = [hc; hi] /\ env.sizes = buf_size bufs /\ env.bounds = [LENGTH cs] ==>
   runs env raster_kernel N (\u (m : aloc -> word32).
     (!i. i < LENGTH cw ==> m (G hc i) = EL i cw) /\
     (!v. v < w * h ==> m (G hi v) = if v < u then pixel cs (v MOD w) (v DIV w) (EL v (EL hi bufs)) else EL v (EL hi bufs)) /\
     (!a. (!v. a <> G hi v) ==> m a = buf_mem bufs a))``,
  rw[runs_def] >>
  qspecl_then [`raster`, `init_thread raster_kernel u`, `m`, `[]`] mp_tac bexec_steps >>
  `init_thread raster_kernel u with cont := [Run raster] = init_thread raster_kernel u`
     by simp[init_thread_def, raster_kernel_def, gpuMachineTheory.thread_component_equality] >>
  simp[raster_bf] >> strip_tac >> first_assum (irule_at Any) >> simp[] >>
  `cmdbuf env m (EL hc bufs)` by fs[cmdbuf_def, buf_size_def, gpuMachineTheory.buf_mem_def] >>
  mp_tac (Q.INST [`cw` |-> `EL hc bufs`, `th` |-> `init_thread raster_kernel u`] raster_thread) >>
  (impl_tac >- fs[init_thread_def, buf_size_def]) >> disch_then SUBST1_TAC >>
  `EL 1 env.handles = hi` by (asm_rewrite_tac [] >> EVAL_TAC) >>
  asm_rewrite_tac [] >> `h * w = w * h` by simp[] >> pop_assum SUBST_ALL_TAC >>
  Cases_on `u < w * h` >> asm_rewrite_tac [] >> rw[combinTheory.APPLY_UPDATE_THM] >> metis_tac[DECIDE ``!u v:num. ~(v < u) /\ v < u + 1 ==> v = u``, DECIDE ``!u v:num. v < u ==> v < u + 1``, DECIDE ``!u:num. u < u + 1``]);

(* The raster kernel draws what the specification says: dispatched over at least one thread per pixel, on a command buffer the
   checker passes and an image of its size, it leaves every buffer as it was but the image, which becomes draw's. *)
Theorem raster_correct:
  decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ hc < LENGTH bufs /\ hi < LENGTH bufs /\ hc <> hi /\
   EL hc bufs = cw /\ LENGTH (EL hi bufs) = w * h /\ 0 < gs /\ w * h <= ngroups * gs /\ ngroups * gs < 4294967296 ==>
   dispatch raster_kernel bufs [hc; hi] [LENGTH cs] ngroups gs = LUPDATE (draw w h cs (EL hi bufs)) hi bufs
Proof
  (strip_tac >> qabbrev_tac `env = denv raster_kernel bufs [hc; hi] [LENGTH cs] ngroups gs` >>
  qabbrev_tac `img = EL hi bufs` >>
  qabbrev_tac `Q = \u (m : aloc -> word32).
     (!i. i < LENGTH cw ==> m (G hc i) = EL i cw) /\
     (!v. v < w * h ==> m (G hi v) = if v < u then pixel cs (v MOD w) (v DIV w) (EL v img) else EL v img) /\
     (!a. (!v. a <> G hi v) ==> m a = buf_mem bufs a)` >>
  qspecl_then [`raster_kernel`, `bufs`, `[hc; hi]`, `[LENGTH cs]`, `ngroups`, `gs`, `env`, `Q`]
    mp_tac (Q.GENL [`kern`, `bufs`, `handles`, `bounds`, `ngroups`, `gs`, `env`, `Q`] barrier_free_dispatch) >>
  impl_tac)
  >- (`env.handles = [hc; hi] /\ env.sizes = buf_size bufs /\ env.bounds = [LENGTH cs]` by simp[Abbr `env`, denv_def] >>
  rpt conj_tac
  >- fs[markerTheory.Abbrev_def]
  >- simp[raster_kernel_def, raster_bf]
  >- simp[]
  >- (qunabbrev_tac `Q` >> qunabbrev_tac `img` >> MATCH_MP_TAC raster_runs >> fs[])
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
  qpat_x_assum `!v. v < h * w ==> _` (qspec_then `x'` mp_tac) >> simp[draw_def, listTheory.EL_GENLIST])
QED

(* ---- For the tiled kernel (fdTile), which runs the same step ---- *)

Theorem step_run = step_run;
Theorem cstep_mode = cstep_mode;
Theorem pixst_setreg = pixst_setreg;
Theorem load_cmd = load_cmd;
Theorem decode_facts = decode_facts;
Theorem urem_n2w = urem_n2w;
Theorem udiv_n2w = udiv_n2w;
Theorem lo_w = lo_w;
Theorem b2w_ne = b2w_ne;
