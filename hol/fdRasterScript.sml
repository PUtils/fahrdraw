(* The raster kernel against the specification: one thread of it, run to its end, leaves its pixel as draw says; and so, with
   fdRun's barrier_free_dispatch, a dispatch of it draws the command buffer's image. *)
Theory fdRaster
Ancestors
  gpuMachine gpuSweep fdSpec fdKernel fdRun fdGrad fdShape list rich_list arithmetic integer_word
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

(* Before a shape paints, the paint state (fdGrad's fillst, registers 52 to 60) turns its colour into the paint's at the pixel. *)
val fillst_upd = prove(``~(52 <= r /\ r <= 60) ==> (fillst (th with regs := (r =+ v) R) src g <=> fillst (th with regs := R) src g)``,
  strip_tac >> `r <> 52 /\ r <> 53 /\ r <> 54 /\ r <> 55 /\ r <> 56 /\ r <> 57 /\ r <> 58 /\ r <> 59 /\ r <> 60` by decide_tac >>
  simp[fillst_def, combinTheory.APPLY_UPDATE_THM]);
val fillst_same = prove(``fillst (th with regs := th.regs) src g <=> fillst th src g``, rewrite_tac[with_same]);
val dofill = qmatch_goalsub_abbrev_tac `bexec rk_fill env TF m` >> qspecl_then [`TF`] mp_tac (Q.GEN `th` fill_g) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TF`, combinTheory.APPLY_UPDATE_THM, fillst_upd, fillst_same]) >> strip_tac >>
  asm_rewrite_tac [] >> simp_tac kss [pairTheory.UNCURRY_DEF, LET_THM] >> qunabbrev_tac `TF`;
val FILLH = ``srcbuf env m src /\ fillst th src g /\ th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\ bound env 1 = 255``;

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
(* A paint command: its nine fields into registers 52 to 60. *)
val paintcmd_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 10 <= LENGTH cw ==>
  ?r'. bexec rk_paintcmd env th m = (th with regs := r', m) /\ r' 52 = EL (pc + 1) cw /\ r' 53 = EL (pc + 2) cw /\
       r' 54 = EL (pc + 3) cw /\ r' 55 = EL (pc + 4) cw /\ r' 56 = EL (pc + 5) cw /\ r' 57 = EL (pc + 6) cw /\
       r' 58 = EL (pc + 7) cw /\ r' 59 = EL (pc + 8) cw /\ r' 60 = EL (pc + 9) cw /\ r' 5 = n2w (pc + 10) /\
       !r. r <> 5 /\ ~(52 <= r /\ r <= 60) ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`, `pc + 5`, `pc + 6`, `pc + 7`, `pc + 8`, `pc + 9`] >>
  asm_simp_tac kss (rk_paintcmd_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  TRY (qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
       simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >> asm_simp_tac kss [wordsTheory.word_add_n2w]) >>
  rpt strip_tac >> rpt (IF_CASES_TAC >- fs[]) >> rewrite_tac[]);
val b2w_and = prove(``(b2w a && b2w b) = b2w (a /\ b)``, Cases_on `a` >> Cases_on `b` >> rewrite_tac[b2w_def] >> EVAL_TAC);
val b2w_ne = prove(``(b2w a <> 0w) = a``, rw[b2w_def]);
val ls_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <=+ n2w b <=> a <= b)``, simp[wordsTheory.word_ls_n2w]);
val lo_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <+ n2w b <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val if_and = prove(``((if a then 1w else 0w) && (if b then 1w else 0w) : word32) = if a /\ b then 1w else 0w``,
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC);
val if_ne = prove(``((if a then 1w else 0w : word32) <> 0w) = a``, Cases_on `a` >> EVAL_TAC);

val rect_run = prove(``cmdbuf env m cw /\ ^FILLH /\ th.regs 5 = n2w pc /\ pc + 6 <= LENGTH cw /\
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ px < 2048 /\ py < 2048 /\ th.regs 4 = n2w mode /\ mode <= 1 /\
    EL (pc + 1) cw = n2w x0 /\ EL (pc + 2) cw = n2w y0 /\ EL (pc + 3) cw = n2w x1 /\ EL (pc + 4) cw = n2w y1 /\
    x0 <= 2048 /\ y0 <= 2048 /\ x1 <= 2048 /\ y1 <= 2048 /\ premul (EL (pc + 5) cw) ==>
  ?r'. bexec rk_rect env th m = (th with regs := r', m) /\
       r' 3 = (if x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1 then paint mode (fill src g px py (EL (pc + 5) cw)) (th.regs 3) else th.regs 3) /\
       r' 5 = n2w (pc + 6) /\ !r. r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 /\ r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 /\
         ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`, `pc + 5`] >>
  asm_simp_tac kss (rk_rect_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, b2w_and, b2w_ne, ls_w, lo_w] >>
  `x0 < 4294967296 /\ y0 < 4294967296 /\ x1 < 4294967296 /\ y1 < 4294967296 /\ px < 4294967296 /\ py < 4294967296` by decide_tac >>
  asm_simp_tac kss [if_and, if_ne, ls_w, lo_w] >> rewrite_tac [GSYM CONJ_ASSOC] >>
  Cases_on `x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1` >> asm_simp_tac kss []
  >- (dofill >> qmatch_goalsub_abbrev_tac `bexec rk_paint env TH m` >>
      qspecl_then [`fill src g px py (EL (pc + 5) cw)`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
      (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, premul_fill]) >> strip_tac >>
      asm_simp_tac kss [Abbr `TH`] >>
      qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
      asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w]) >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w]);
(* A clip command: whether the pixel is in its rectangle into register 85. *)
val clip_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 5 <= LENGTH cw /\
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ px < 2048 /\ py < 2048 /\
    EL (pc + 1) cw = n2w x0 /\ EL (pc + 2) cw = n2w y0 /\ EL (pc + 3) cw = n2w x1 /\ EL (pc + 4) cw = n2w y1 /\
    x0 <= 2048 /\ y0 <= 2048 /\ x1 <= 2048 /\ y1 <= 2048 ==>
  ?r'. bexec rk_clip env th m = (th with regs := r', m) /\
       r' 85 = (if x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1 then 1w else 0w) /\ r' 5 = n2w (pc + 5) /\
       !r. r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 /\ r <> 85 ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`] >>
  asm_simp_tac kss (rk_clip_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, b2w_and, b2w_ne, ls_w, lo_w] >>
  `x0 < 4294967296 /\ y0 < 4294967296 /\ x1 < 4294967296 /\ y1 < 4294967296 /\ px < 4294967296 /\ py < 4294967296` by decide_tac >>
  asm_simp_tac kss [if_and, if_ne, ls_w, lo_w] >> rewrite_tac [GSYM CONJ_ASSOC] >>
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
val run_rw3 = wordsTheory.n2w_11 :: run_rw;
val nopaint = qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w];
val dopaint = qspecl_then [`fill src g px py (EL (pc + 7) cw)`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, premul_fill]) >> strip_tac >>
  asm_simp_tac kss [Abbr `TH`] >> qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w];
val fin = `edge (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) = E` by fs[markerTheory.Abbrev_def] >>
  `(0 < E) = (~(E < 0) /\ E <> 0)` by intLib.ARITH_TAC >>
  rewrite_tac [covers_def, covers_at_def, LET_THM] >> BETA_TAC >> asm_rewrite_tac [GSYM CONJ_ASSOC] >>
  TRY (IF_CASES_TAC >> asm_rewrite_tac [] >> simp_tac kss [] >>
       TRY (dofill >> qmatch_goalsub_abbrev_tac `bexec rk_paint env TH _` >> dopaint >> NO_TAC)) >>
  simp_tac kss [] >> nopaint;
val tri_run = prove(``cmdbuf env m cw /\ ^FILLH /\ th.regs 5 = n2w pc /\ pc + 8 <= LENGTH cw /\
    px < 2048 /\ py < 2048 /\ th.regs 4 = n2w mode /\ mode <= 1 /\
    EL (pc + 1) cw = n2w x0 /\ EL (pc + 2) cw = n2w y0 /\ EL (pc + 3) cw = n2w x1 /\ EL (pc + 4) cw = n2w y1 /\
    EL (pc + 5) cw = n2w x2 /\ EL (pc + 6) cw = n2w y2 /\
    x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 /\ premul (EL (pc + 7) cw) ==>
  ?r'. bexec rk_tri env th m = (th with regs := r', m) /\
       r' 3 = (if covers (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) px py then paint mode (fill src g px py (EL (pc + 7) cw)) (th.regs 3) else th.regs 3) /\
       r' 5 = n2w (pc + 8) /\
       !r. r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 /\ r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 /\ r <> 12 /\ r <> 13 /\
           r <> 14 /\ r <> 15 /\ ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) ==> r' r = th.regs r``,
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

(* ---- Images: the coordinates, the taps, the mix and the shading in words are the specification's in numbers ---- *)

val udiv_n2w = prove(``0 < w /\ a < 4294967296 /\ w < 4294967296 ==> udiv (n2w a) (n2w w : word32) = n2w (a DIV w)``,
  rw[udiv_def, wordsTheory.word_div_def] >> fs[]);
val urem_n2w = prove(``0 < w /\ a < 4294967296 /\ w < 4294967296 ==> urem (n2w a) (n2w w : word32) = n2w (a MOD w)``,
  rw[urem_def, wordsTheory.word_mod_def] >> fs[]);
val sub_w = prove(``b <= a /\ a < 4294967296 ==> (n2w a - n2w b : word32) = n2w (a - b)``, simp[wordsTheory.n2w_sub]);
(* The coordinate in words is coord, and lies before the source rect's end. *)
val coord_lt = prove(``d0 <= p /\ p < d1 /\ s0 < s1 ==> coord d0 d1 s0 s1 p < 256 * s1``,
  strip_tac >> rewrite_tac[coord_def] >>
  qabbrev_tac `k = p - d0` >> qabbrev_tac `dw = d1 - d0` >> qabbrev_tac `sw = s1 - s0` >>
  `2 * k + 1 < 2 * dw /\ 0 < sw /\ 0 < dw /\ s1 = s0 + sw` by (unabbrev_all_tac >> decide_tac) >>
  `256 * (2 * k + 1) * sw < (256 * sw) * (2 * dw)` by
     (`256 * (2 * k + 1) * sw = (256 * sw) * (2 * k + 1)` by simp[] >> pop_assum SUBST1_TAC >> simp[LT_MULT_LCANCEL]) >>
  `(256 * (2 * k + 1) * sw) DIV (2 * dw) < 256 * sw` by simp[DIV_LT_X] >> simp[]);
val coord_w = prove(``d0 <= p /\ p < d1 /\ d1 <= 2048 /\ s0 < s1 /\ s1 <= 2048 ==>
   (256w * n2w s0 + udiv (256w * (2w * (n2w p - n2w d0) + 1w) * (n2w s1 - n2w s0)) (2w * (n2w d1 - n2w d0)) : word32) =
   n2w (coord d0 d1 s0 s1 p)``,
  strip_tac >> `p - d0 < 2048 /\ s1 - s0 <= 2048 /\ d1 - d0 <= 2048` by decide_tac >>
  `256 * (2 * (p - d0) + 1) * (s1 - s0) <= 256 * 4095 * 2048` by (irule LESS_MONO_MULT2 >> simp[]) >>
  simp[sub_w, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >>
  `0 < 2 * (d1 - d0) /\ 2 * (d1 - d0) < 4294967296` by decide_tac >>
  `256 * ((2 * (p - d0) + 1) * (s1 - s0)) < 4294967296` by fs[] >>
  simp[udiv_n2w, coord_def, wordsTheory.word_add_n2w] >>
  `(256 * ((2 * (p - d0) + 1) * (s1 - s0))) DIV (2 * (d1 - d0)) <= 256 * ((2 * (p - d0) + 1) * (s1 - s0))` by simp[DIV_LESS_EQ] >>
  simp[]);
val taps_ok = prove(``u < 256 * s1 /\ s0 < s1 /\ taps u s0 s1 = (i, j, f) ==> s0 <= i /\ i < s1 /\ s0 <= j /\ j < s1 /\ f < 256``,
  rewrite_tac[taps_def] >> IF_CASES_TAC >> simp_tac std_ss [LET_THM] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  TRY (`256 * s0 <= u - 128 /\ u - 128 < 256 * s1` by decide_tac >>
       `s0 <= (u - 128) DIV 256 /\ (u - 128) DIV 256 < s1` by simp[X_LE_DIV, DIV_LT_X]) >>
  rw[] >> decide_tac);
val A1 = prove(``(x:word32) >>> k = n2w (w2n x DIV 2 ** k)``,
  ONCE_REWRITE_TAC [GSYM wordsTheory.w2n_11] >> REWRITE_TAC [wordsTheory.w2n_lsr, wordsTheory.w2n_n2w] >>
  CONV_TAC SYM_CONV >> irule LESS_MOD >> irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n x` >>
  REWRITE_TAC [wordsTheory.w2n_lt] >> irule DIV_LESS_EQ >> simp[]);
val A2 = prove(``(n2w a : word32) && 255w = n2w (a MOD 256)``,
  `(255w:word32) = n2w (2 ** 8 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[wordsTheory.WORD_AND_EXP_SUB1] >> EVAL_TAC);
val chan_w = prove(``((x:word32) >>> (8 * i)) && 255w = n2w (chan x i)``, rewrite_tac[A1, A2, chan_def]);
val chan_lt = prove(``chan x i < 256``, simp[chan_def]);
(* The weights of a bilinear sample sum to 65536, so a mixed channel is a channel. *)
val wsum = prove(``(fx:num) <= 256 /\ (fy:num) <= 256 /\ fx <= 256 /\ fy <= 256 ==> (256 - fx) * (256 - fy) + fx * (256 - fy) + (256 - fx) * fy + fx * fy = 65536``,
  strip_tac >> qabbrev_tac `X = 256 - fx` >> qabbrev_tac `Y = 256 - fy` >>
  `X + fx = 256 /\ Y + fy = 256` by (unabbrev_all_tac >> decide_tac) >>
  `(X + fx) * (Y + fy) = X * Y + fx * Y + X * fy + fx * fy` by simp[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> rfs[]);
val chan_le = prove(``chan x i <= 255``, `chan x i < 256` by simp[chan_lt] >> decide_tac);
val mix_sum = prove(``(fx:num) < 256 /\ (fy:num) < 256 ==>
   chan t00 i * ((256 - fx) * (256 - fy)) + chan t10 i * (fx * (256 - fy)) + chan t01 i * ((256 - fx) * fy) + chan t11 i * (fx * fy) <= 255 * 65536``,
  strip_tac >> qabbrev_tac `a = (256 - fx) * (256 - fy)` >> qabbrev_tac `b = fx * (256 - fy)` >> qabbrev_tac `c = (256 - fx) * fy` >> qabbrev_tac `d = fx * fy` >>
  `a + b + c + d = 65536` by (unabbrev_all_tac >> irule wsum >> simp[]) >>
  `chan t00 i * a <= 255 * a /\ chan t10 i * b <= 255 * b /\ chan t01 i * c <= 255 * c /\ chan t11 i * d <= 255 * d` by
     (rpt conj_tac >> irule LESS_MONO_MULT >> rewrite_tac[chan_le]) >>
  `255 * a + 255 * b + 255 * c + 255 * d = 255 * (a + b + c + d)` by simp[LEFT_ADD_DISTRIB] >> decide_tac);
val mix_lt = prove(``(fx:num) < 256 /\ (fy:num) < 256 ==> mix t00 t10 t01 t11 fx fy i < 256``,
  strip_tac >> mp_tac mix_sum >> (impl_tac >- simp[]) >> strip_tac >> rewrite_tac[mix_def] >> `0 < 65536n` by decide_tac >> asm_simp_tac std_ss [DIV_LT_X] >> decide_tac);
val mix_w = prove(``(fx:num) < 256 /\ (fy:num) < 256 ==>
   (udiv (((((t00 >>> (8 * i)) && 255w) * ((256w - n2w fx) * (256w - n2w fy)) + ((t10 >>> (8 * i)) && 255w) * (n2w fx * (256w - n2w fy))) +
           ((t01 >>> (8 * i)) && 255w) * ((256w - n2w fx) * n2w fy)) + ((t11 >>> (8 * i)) && 255w) * (n2w fx * n2w fy) + 32768w) 65536w : word32) =
   n2w (mix t00 t10 t01 t11 fx fy i)``,
  strip_tac >> mp_tac mix_sum >> (impl_tac >- simp[]) >> strip_tac >> rewrite_tac[chan_w] >>
  `fx <= 256 /\ fy <= 256` by decide_tac >>
  asm_simp_tac std_ss [sub_w, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w, DECIDE ``x <= 256 ==> 256 < 4294967296n``] >>
  rewrite_tac[mix_def] >> irule udiv_n2w >> decide_tac);
val opa_lt = prove(``(c:num) < 256 /\ (o':num) <= 255 ==> (c * o' + 127) DIV 255 < 256``,
  strip_tac >> `c * o' <= 255 * 255` by (irule LESS_MONO_MULT2 >> simp[]) >> simp[DIV_LT_X]);
val opa_w = prove(``(c:num) < 256 /\ (o':num) <= 255 ==> udiv (n2w c * n2w o' + 127w) (255w : word32) = n2w ((c * o' + 127) DIV 255)``,
  strip_tac >> `c * o' <= 255 * 255` by (irule LESS_MONO_MULT2 >> simp[]) >>
  rewrite_tac[wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >> irule udiv_n2w >> decide_tac);
val pack4w = blastLib.BBLAST_PROVE ``(a:word32) <+ 256w /\ b <+ 256w /\ c <+ 256w /\ d <+ 256w ==>
   ((a || b << 8) || (c << 16 || d << 24)) = a + b * 256w + c * 65536w + d * 16777216w``;
val lo_w = prove(``a < 4294967296 /\ b < 4294967296 ==> ((n2w a : word32) <+ n2w b <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val pack4 = prove(``(a:num) < 256 /\ (b:num) < 256 /\ (c:num) < 256 /\ (d:num) < 256 ==>
   (((n2w a || n2w b << 8) || (n2w c << 16 || n2w d << 24)) : word32) = n2w (a + 256 * b + 65536 * c + 16777216 * d)``,
  strip_tac >> mp_tac (INST [``a:word32`` |-> ``n2w a : word32``, ``b:word32`` |-> ``n2w b : word32``, ``c:word32`` |-> ``n2w c : word32``, ``d:word32`` |-> ``n2w d : word32``] pack4w) >> (impl_tac >- simp[lo_w]) >> disch_then SUBST1_TAC >>
  simp[wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w]);
val dm256 = prove(``(a:num) < 256 ==> (a + 256 * q) MOD 256 = a /\ (a + 256 * q) DIV 256 = q``,
  strip_tac >> conj_tac >- simp[] >> `a + 256 * q = q * 256 + a` by simp[] >> pop_assum SUBST1_TAC >> simp[ADD_DIV_ADD_DIV, LESS_DIV_EQ_ZERO]);
val chan_pack = prove(``(a:num) < 256 /\ (b:num) < 256 /\ (c:num) < 256 /\ (d:num) < 256 ==>
   chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 0 = a /\ chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 1 = b /\
   chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 2 = c /\ chan (n2w (a + 256 * b + 65536 * c + 16777216 * d) : word32) 3 = d``,
  strip_tac >> `a + 256 * b + 65536 * c + 16777216 * d = a + 256 * (b + 256 * (c + 256 * d))` by simp[] >> pop_assum SUBST1_TAC >>
  `a + 256 * (b + 256 * (c + 256 * d)) < 4294967296` by decide_tac >>
  `2 ** (8 * 1) = 256 /\ 2 ** (8 * 2) = 256 * 256 /\ 2 ** (8 * 3) = 256 * 256 * 256 /\ 2 ** (8 * 0) = 1` by EVAL_TAC >>
  asm_rewrite_tac[chan_def] >> simp_tac std_ss [wordsTheory.w2n_n2w, wordsTheory.dimword_32] >>
  `!X. X DIV 65536 = X DIV 256 DIV 256 /\ X DIV 16777216 = X DIV 256 DIV 256 DIV 256` by simp[DIV_DIV_DIV_MULT] >>
  asm_simp_tac std_ss [LESS_MOD, EXP, dm256] >>
  `c + 256 * d < 256 * 256` by decide_tac >> asm_simp_tac std_ss [dm256, LESS_MOD]);
val kss = std_ss ++ simpLib.rewrites (#rewrs (TypeBase.simpls_of ``:thread``));
val run_rw = [bexec_def, eval_def, binop_def, setreg_def, combinTheory.APPLY_UPDATE_THM, gpuMachineTheory.thread_component_equality,
              LET_THM, pairTheory.UNCURRY_DEF];
val run_rw2 = b2w_def :: wordsTheory.n2w_11 :: run_rw;
val taps_tm = ``Seq (If (Bin ULt (Reg ru) (Bin IAdd (Bin IMul (Const 256w) (Reg rs0)) (Const 128w)))
        (Seq (Set ri0 (Reg rs0)) (Set rf (Const 0w)))
        (Seq (Set ri0 (Bin UDiv (Bin ISub (Reg ru) (Const 128w)) (Const 256w)))
          (Set rf (Bin URem (Bin ISub (Reg ru) (Const 128w)) (Const 256w)))))
      (If (Bin ULt (Bin IAdd (Reg ri0) (Const 1w)) (Reg rs1))
        (Set ri1 (Bin IAdd (Reg ri0) (Const 1w)))
        (Set ri1 (Reg ri0)))``;
val taps_run = prove(``th.regs ru = n2w u /\ th.regs rs0 = n2w s0 /\ th.regs rs1 = n2w s1 /\ u < 256 * s1 /\ s0 < s1 /\ s1 <= 2048 /\
    ri0 <> ru /\ ri0 <> rs0 /\ ri0 <> rs1 /\ rf <> ru /\ rf <> rs0 /\ rf <> rs1 /\ rf <> ri0 /\ ri1 <> ri0 /\ ri1 <> rf /\
    taps u s0 s1 = (i, j, f) ==>
    ?r'. bexec ^taps_tm env th m = (th with regs := r', m) /\ r' ri0 = n2w i /\ r' rf = n2w f /\ r' ri1 = n2w j /\
         !r. r <> ri0 /\ r <> rf /\ r <> ri1 ==> r' r = th.regs r``,
  strip_tac >> drule_all taps_ok >> strip_tac >>
  `(n2w u <+ (256w * n2w s0 + 128w : word32) <=> u < 256 * s0 + 128)` by
     (rewrite_tac[wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >> irule lo_w >> decide_tac) >>
  `!x. x < s1 ==> ((n2w (x + 1) <+ (n2w s1 : word32)) <=> x + 1 < s1)` by
     (rpt strip_tac >> irule lo_w >> decide_tac) >>
  `128 <= u ==> udiv (n2w u - 128w) (256w : word32) = n2w ((u - 128) DIV 256) /\ urem (n2w u - 128w) (256w : word32) = n2w ((u - 128) MOD 256)` by
     (strip_tac >> `u < 4294967296 /\ u - 128 < 4294967296` by decide_tac >> simp[sub_w, udiv_n2w, urem_n2w]) >>
  qpat_x_assum `taps _ _ _ = _` mp_tac >> rewrite_tac[taps_def] >> Cases_on `u < 256 * s0 + 128` >> asm_simp_tac std_ss [LET_THM] >>
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  TRY (`128 <= u` by decide_tac >> qpat_x_assum `128 <= u ==> _` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  asm_simp_tac kss (wordsTheory.dimword_32 :: run_rw2) >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  TRY (Cases_on `i + 1 < s1`) >> TRY (Cases_on `(u - 128) DIV 256 + 1 < s1`) >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >> simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >>
  rw[] >> fs[]);
val evc = TOP_DEPTH_CONV (fn t => if is_comb t andalso null (free_vars t) andalso
                                      (type_of t = ``:num`` orelse type_of t = ``:bool``) andalso
                                      not (numSyntax.is_numeral t) then CHANGED_CONV EVAL t else NO_CONV t);
val seq_run = prove(``bexec s1 env th m = (th with regs := r1, m) ==> bexec (Seq s1 s2) env th m = bexec s2 env (th with regs := r1) m``,
  simp[bexec_def]);
(* Buffer 2 holds the sources, each of them memory: fdGrad's srcbuf. *)
val srcbuf_def = fdGradTheory.srcbuf_def;
val load_src = fdGradTheory.load_src;
val mix_ws = map (fn i => REWRITE_RULE [wordsTheory.word_mul_n2w] (SIMP_RULE std_ss [] (Q.INST [`i` |-> i] mix_w))) [`0`, `1`, `2`, `3`];
val at_lt = prove(``(x:num) < iw /\ y < ih /\ iw <= st /\ off + (ih - 1) * st + iw <= L ==> off + (y * st + x) < L``,
  strip_tac >> `y <= ih - 1` by decide_tac >> `y * st <= (ih - 1) * st` by simp[] >> decide_tac);
val bil_run = prove(``srcbuf env m src /\
    th.regs 28 = n2w u /\ th.regs 29 = n2w sx0 /\ th.regs 32 = n2w sx1 /\ th.regs 34 = n2w v /\ th.regs 35 = n2w sy0 /\
    th.regs 38 = n2w sy1 /\ th.regs 40 = n2w off /\ th.regs 41 = n2w st /\
    u < 256 * sx1 /\ v < 256 * sy1 /\ sx0 < sx1 /\ sx1 <= iw /\ iw <= st /\ st <= 2048 /\ sy0 < sy1 /\ sy1 <= ih /\ ih <= 2048 /\
    off + (ih - 1) * st + iw <= LENGTH src /\ taps u sx0 sx1 = (x0, x1, fx) /\ taps v sy0 sy1 = (y0, y1, fy) ==>
    ?r'. bexec rk_bilinear env th m = (th with regs := r', m) /\
      (!i. i < 4 ==> r' (46 + i) = n2w (mix (EL (off + (y0 * st + x0)) src) (EL (off + (y0 * st + x1)) src)
                                              (EL (off + (y1 * st + x0)) src) (EL (off + (y1 * st + x1)) src) fx fy i)) /\
      !r. (r < 28 \/ r = 51) ==> r' r = th.regs r``,
  (strip_tac >> qspecl_then [`28`, `29`, `32`, `30`, `31`, `33`, `u`, `sx0`, `sx1`, `x0`, `x1`, `fx`, `th`, `env`, `m`] mp_tac (Q.GENL [`ru`, `rs0`, `rs1`, `ri0`, `rf`, `ri1`, `u`, `s0`, `s1`, `i`, `j`, `f`, `th`, `env`, `m`] taps_run) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac) >>> HEADGOAL
  (qspecl_then [`34`, `35`, `38`, `36`, `37`, `39`, `v`, `sy0`, `sy1`, `y0`, `y1`, `fy`, `th with regs := r'`, `env`, `m`] mp_tac (Q.GENL [`ru`, `rs0`, `rs1`, `ri0`, `rf`, `ri1`, `u`, `s0`, `s1`, `i`, `j`, `f`, `th`, `env`, `m`] taps_run) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac) >>> HEADGOAL
  (qspecl_then [`u`, `sx0`, `sx1`, `x0`, `x1`, `fx`] mp_tac (Q.GENL [`u`, `s0`, `s1`, `i`, `j`, `f`] taps_ok) >> (impl_tac >- simp[]) >> strip_tac >> qspecl_then [`v`, `sy0`, `sy1`, `y0`, `y1`, `fy`] mp_tac (Q.GENL [`u`, `s0`, `s1`, `i`, `j`, `f`] taps_ok) >> (impl_tac >- simp[]) >> strip_tac) >>> HEADGOAL
  (rewrite_tac[rk_bilinear_def] >> qpat_x_assum `bexec _ env th m = _` (fn th => rewrite_tac [MATCH_MP seq_run th]) >> qpat_x_assum `bexec _ env (th with regs := r') m = _` (fn th => rewrite_tac [MATCH_MP seq_run th])) >>> HEADGOAL
  (map_every (fn (x, y) => mp_tac (Q.INST [`j` |-> [QUOTE ("off + (" ^ y ^ " * st + " ^ x ^ ")")]] load_src) >> (impl_tac >- (conj_tac >- simp[] >> irule at_lt >> qexistsl_tac [`ih`, `iw`] >> rpt conj_tac >> TRY decide_tac >> first_assum ACCEPT_TAC)) >> strip_tac) [("x0", "y0"), ("x1", "y0"), ("x0", "y1"), ("x1", "y1")]) >>> HEADGOAL
  (asm_simp_tac kss (wordsTheory.word_mul_n2w :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w]) >>> HEADGOAL
  (conj_tac >- (rpt strip_tac >> `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> rpt BasicProvers.VAR_EQ_TAC >> asm_simp_tac std_ss mix_ws)) >>> HEADGOAL
  (rpt strip_tac >> asm_simp_tac std_ss [] >> fs[]));
val chan_ws = map (fn i => SIMP_RULE std_ss [] (Q.INST [`i` |-> i] chan_w)) [`0`, `1`, `2`, `3`];
val near_run = prove(``srcbuf env m src /\ th.regs 28 = n2w u /\ th.regs 34 = n2w v /\ th.regs 40 = n2w off /\ th.regs 41 = n2w st /\
    u < 256 * sx1 /\ v < 256 * sy1 /\ sx1 <= iw /\ iw <= st /\ st <= 2048 /\ sy1 <= ih /\ ih <= 2048 /\
    off + (ih - 1) * st + iw <= LENGTH src ==>
    ?r'. bexec rk_nearest env th m = (th with regs := r', m) /\
      (!i. i < 4 ==> r' (46 + i) = n2w (chan (EL (off + (v DIV 256 * st + u DIV 256)) src) i)) /\
      !r. (r < 28 \/ r = 51) ==> r' r = th.regs r``,
  (strip_tac >> `u DIV 256 < iw /\ v DIV 256 < ih` by simp[DIV_LT_X] >>
  `u < 4294967296 /\ v < 4294967296` by decide_tac >>
  mp_tac (Q.INST [`j` |-> `off + (v DIV 256 * st + u DIV 256)`] load_src) >>
  (impl_tac >- (conj_tac >- simp[] >> irule at_lt >> qexistsl_tac [`ih`, `iw`] >> rpt conj_tac >> TRY decide_tac >> first_assum ACCEPT_TAC)) >> strip_tac) >>> HEADGOAL
  (rewrite_tac[rk_nearest_def] >> asm_simp_tac kss (udiv_n2w :: wordsTheory.word_mul_n2w :: wordsTheory.word_add_n2w :: run_rw2) >>
  CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (conj_tac >- (rpt strip_tac >> `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> rpt BasicProvers.VAR_EQ_TAC >> asm_simp_tac std_ss chan_ws)) >>> HEADGOAL
  (rpt strip_tac >> rw[] >> fs[]));
val min_l = prove(``(b:num) < a ==> MIN a b = b``, rw[MIN_DEF]);
val min_r = prove(``~((b:num) < a) ==> MIN a b = a``, rw[MIN_DEF]);
val if_ne = prove(``((if a then 1w else 0w : word32) <> 0w) = a``, Cases_on `a` >> EVAL_TAC);
val min_if = prove(``(if (b:num) < a then b else a) = MIN a b``, rw[MIN_DEF] >> decide_tac);
val premul_pack = prove(``(a:num) < 256 /\ (b:num) < 256 /\ (c:num) < 256 /\ (d:num) < 256 ==>
   premul (n2w (MIN a d + 256 * MIN b d + 65536 * MIN c d + 16777216 * d) : word32)``,
  strip_tac >> `MIN a d < 256 /\ MIN b d < 256 /\ MIN c d < 256` by simp[MIN_DEF] >>
  mp_tac (Q.INST [`a` |-> `MIN a d`, `b` |-> `MIN b d`, `c` |-> `MIN c d`] chan_pack) >> (impl_tac >- asm_rewrite_tac []) >>
  strip_tac >> asm_rewrite_tac [premul_def] >> simp[MIN_DEF]);
val shade_run = prove(``th.regs 46 = n2w c0 /\ th.regs 47 = n2w c1 /\ th.regs 48 = n2w c2 /\ th.regs 49 = n2w c3 /\
    (c0:num) < 256 /\ (c1:num) < 256 /\ (c2:num) < 256 /\ (c3:num) < 256 /\ th.regs 51 = n2w opa /\ opa <= 255 /\
    th.regs 4 = n2w mode /\ mode <= 1 ==>
    ?r'. bexec rk_shade env th m = (th with regs := r', m) /\
      r' 3 = paint mode (n2w (MIN ((c0 * opa + 127) DIV 255) ((c3 * opa + 127) DIV 255) +
                              256 * MIN ((c1 * opa + 127) DIV 255) ((c3 * opa + 127) DIV 255) +
                              65536 * MIN ((c2 * opa + 127) DIV 255) ((c3 * opa + 127) DIV 255) +
                              16777216 * ((c3 * opa + 127) DIV 255))) (th.regs 3) /\
      !r. r < 28 /\ r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 ==> r' r = th.regs r``,
  (strip_tac >> map_every (fn c => mp_tac (Q.INST [`c` |-> c, `o'` |-> `opa`] opa_lt) >> (impl_tac >- simp[]) >> strip_tac) [`c0`, `c1`, `c2`, `c3`] >>
  qabbrev_tac `s0 = (c0 * opa + 127) DIV 255` >> qabbrev_tac `s1 = (c1 * opa + 127) DIV 255` >>
  qabbrev_tac `s2 = (c2 * opa + 127) DIV 255` >> qabbrev_tac `s3 = (c3 * opa + 127) DIV 255`) >>> HEADGOAL
  (`!c. c < 256 ==> udiv (n2w c * n2w opa + 127w) (255w : word32) = n2w ((c * opa + 127) DIV 255)` by (rpt strip_tac >> irule opa_w >> simp[])) >>> HEADGOAL
  (rewrite_tac[rk_shade_def] >> asm_simp_tac kss run_rw2 >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
  `s0 < 4294967296 /\ s1 < 4294967296 /\ s2 < 4294967296 /\ s3 < 4294967296` by decide_tac >> asm_simp_tac kss [lo_w, combinTheory.APPLY_UPDATE_THM]) >>> HEADGOAL
  (Cases_on `s3 < s0` >> Cases_on `s3 < s1` >> Cases_on `s3 < s2` >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, lo_w, if_ne] >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, lo_w, if_ne] >> CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, pack4] >>
  `premul (n2w (MIN s0 s3 + 256 * MIN s1 s3 + 65536 * MIN s2 s3 + 16777216 * s3) : word32)` by (irule premul_pack >> simp[]) >>
  qpat_x_assum `premul _` mp_tac >> asm_simp_tac std_ss [min_l, min_r] >> strip_tac >> asm_simp_tac std_ss [min_l, min_r] >>
  qmatch_goalsub_abbrev_tac `bexec rk_paint env TH m` >>
  qspecl_then [`TH.regs 0`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >> asm_simp_tac kss [Abbr `TH`] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> rw[] >> decide_tac));
val coord_lt2 = prove(``d0 <= p /\ p < d1 /\ s0 < s1 ==> coord d0 d1 s0 s1 p < 256 * s1``, metis_tac[coord_lt]);
val image_run = prove(``cmdbuf env m cw /\ srcbuf env m src /\ th.regs 5 = n2w pc /\ pc + 15 <= LENGTH cw /\
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ px < 2048 /\ py < 2048 /\ th.regs 4 = n2w mode /\ mode <= 1 /\
    EL (pc + 1) cw = n2w off /\ EL (pc + 4) cw = n2w st /\ EL (pc + 5) cw = n2w dx0 /\ EL (pc + 6) cw = n2w dy0 /\
    EL (pc + 7) cw = n2w dx1 /\ EL (pc + 8) cw = n2w dy1 /\ EL (pc + 9) cw = n2w sx0 /\ EL (pc + 10) cw = n2w sy0 /\
    EL (pc + 11) cw = n2w sx1 /\ EL (pc + 12) cw = n2w sy1 /\ EL (pc + 13) cw = n2w f /\ EL (pc + 14) cw = n2w opa /\
    image_ok iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa /\ off + (ih - 1) * st + iw <= LENGTH src ==>
    ?r'. bexec rk_image env th m = (th with regs := r', m) /\
      r' 3 = (if dx0 <= px /\ px < dx1 /\ dy0 <= py /\ py < dy1 then
                paint mode (sample src off st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa px py) (th.regs 3) else th.regs 3) /\
      r' 5 = n2w (pc + 15) /\
      !r. r < 28 /\ r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 /\ r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 ==> r' r = th.regs r``,
  (strip_tac >> fs[image_ok_def, max_side_def] >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 4`, `pc + 5`, `pc + 6`, `pc + 7`, `pc + 8`, `pc + 9`, `pc + 10`, `pc + 11`, `pc + 12`, `pc + 13`, `pc + 14`]) >>> HEADGOAL
  (asm_simp_tac kss (rk_image_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, b2w_and, b2w_ne] >>
  `dx0 < 4294967296 /\ dy0 < 4294967296 /\ dx1 < 4294967296 /\ dy1 < 4294967296 /\ px < 4294967296 /\ py < 4294967296` by decide_tac >>
  asm_simp_tac kss [if_and, if_ne, ls_w, lo_w] >> rewrite_tac [GSYM CONJ_ASSOC]) >>> HEADGOAL
  (Cases_on `dx0 <= px /\ px < dx1 /\ dy0 <= py /\ py < dy1` >> asm_rewrite_tac []) >>> HEADGOAL
  (pop_assum strip_assume_tac >> `f MOD 4294967296 = f` by simp[] >> pop_assum SUBST1_TAC >>
  qspecl_then [`dx0`, `dx1`, `sx0`, `sx1`, `px`] mp_tac (Q.GENL [`d0`, `d1`, `s0`, `s1`, `p`] coord_w) >> (impl_tac >- simp[]) >> disch_then SUBST1_TAC >>
  qspecl_then [`dy0`, `dy1`, `sy0`, `sy1`, `py`] mp_tac (Q.GENL [`d0`, `d1`, `s0`, `s1`, `p`] coord_w) >> (impl_tac >- simp[]) >> disch_then SUBST1_TAC >>
  qabbrev_tac `u = coord dx0 dx1 sx0 sx1 px` >> qabbrev_tac `v = coord dy0 dy1 sy0 sy1 py` >>
  `u < 256 * sx1 /\ v < 256 * sy1` by (unabbrev_all_tac >> conj_tac >> irule coord_lt >> simp[])) >>> HEADGOAL
  (Cases_on `f = 1` >> asm_rewrite_tac []) >>> HEADGOAL
  (`?x0 x1 fx. taps u sx0 sx1 = (x0, x1, fx)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  `?y0 y1 fy. taps v sy0 sy1 = (y0, y1, fy)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  qmatch_goalsub_abbrev_tac `bexec rk_bilinear env TH m` >>
  qspecl_then [`TH`] mp_tac (Q.GEN `th` bil_run) >> (impl_tac >- (simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> decide_tac)) >> strip_tac >>
  asm_rewrite_tac [] >> simp_tac std_ss [pairTheory.UNCURRY_DEF, LET_THM]) >>> HEADGOAL
  (qpat_assum `!i. i < 4 ==> r' (46 + i) = _` (fn th => map_every (fn k => assume_tac (SIMP_RULE std_ss [] (Q.SPEC k th))) [`0`, `1`, `2`, `3`]) >>
  qabbrev_tac `T00 = EL (off + (y0 * st + x0)) src` >> qabbrev_tac `T10 = EL (off + (y0 * st + x1)) src` >>
  qabbrev_tac `T01 = EL (off + (y1 * st + x0)) src` >> qabbrev_tac `T11 = EL (off + (y1 * st + x1)) src` >>
  qspecl_then [`u`, `sx0`, `sx1`, `x0`, `x1`, `fx`] mp_tac (Q.GENL [`u`, `s0`, `s1`, `i`, `j`, `f`] taps_ok) >> (impl_tac >- simp[]) >> strip_tac >>
  qspecl_then [`v`, `sy0`, `sy1`, `y0`, `y1`, `fy`] mp_tac (Q.GENL [`u`, `s0`, `s1`, `i`, `j`, `f`] taps_ok) >> (impl_tac >- simp[]) >> strip_tac >>
  qspecl_then [`TH with regs := r'`, `mix T00 T10 T01 T11 fx fy 0`, `mix T00 T10 T01 T11 fx fy 1`, `mix T00 T10 T01 T11 fx fy 2`,
               `mix T00 T10 T01 T11 fx fy 3`, `opa`, `mode`, `env`, `m`] mp_tac (Q.GENL [`th`, `c0`, `c1`, `c2`, `c3`, `opa`, `mode`, `env`, `m`] shade_run) >>
  (impl_tac >- (asm_simp_tac kss [mix_lt] >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM])) >> strip_tac >>
  asm_rewrite_tac [] >> simp_tac kss [pairTheory.UNCURRY_DEF, LET_THM]) >>> HEADGOAL
  (`sample src off st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 1 opa px py =
     n2w (MIN ((mix T00 T10 T01 T11 fx fy 0 * opa + 127) DIV 255) ((mix T00 T10 T01 T11 fx fy 3 * opa + 127) DIV 255) +
          256 * MIN ((mix T00 T10 T01 T11 fx fy 1 * opa + 127) DIV 255) ((mix T00 T10 T01 T11 fx fy 3 * opa + 127) DIV 255) +
          65536 * MIN ((mix T00 T10 T01 T11 fx fy 2 * opa + 127) DIV 255) ((mix T00 T10 T01 T11 fx fy 3 * opa + 127) DIV 255) +
          16777216 * ((mix T00 T10 T01 T11 fx fy 3 * opa + 127) DIV 255))` by
     (qpat_x_assum `taps u _ _ = _` mp_tac >> qpat_x_assum `taps v _ _ = _` mp_tac >>
      simp_tac std_ss [sample_def, LET_THM, Abbr `u`, Abbr `v`] >> rpt strip_tac >> asm_simp_tac std_ss [pairTheory.UNCURRY_DEF] >>
      simp[Abbr `T00`, Abbr `T10`, Abbr `T01`, Abbr `T11`])) >>> HEADGOAL
  (qexists_tac `(5 =+ r'' 5 + 15w) r''` >> simp_tac kss [Abbr `TH`, gpuMachineTheory.thread_component_equality] >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >> fs[]) >>> HEADGOAL
  (`f = 0` by decide_tac >> qmatch_goalsub_abbrev_tac `bexec rk_nearest env TH m` >>
  qspecl_then [`TH`] mp_tac (Q.GEN `th` near_run) >> (impl_tac >- (simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> decide_tac)) >> strip_tac >>
  asm_rewrite_tac [] >> simp_tac std_ss [pairTheory.UNCURRY_DEF, LET_THM] >>
  qpat_assum `!i. i < 4 ==> r' (46 + i) = _` (fn th => map_every (fn k => assume_tac (SIMP_RULE std_ss [] (Q.SPEC k th))) [`0`, `1`, `2`, `3`]) >>
  qabbrev_tac `T0 = EL (off + (v DIV 256 * st + u DIV 256)) src` >>
  qspecl_then [`TH with regs := r'`, `chan T0 0`, `chan T0 1`, `chan T0 2`, `chan T0 3`, `opa`, `mode`, `env`, `m`] mp_tac
    (Q.GENL [`th`, `c0`, `c1`, `c2`, `c3`, `opa`, `mode`, `env`, `m`] shade_run) >>
  (impl_tac >- (asm_simp_tac kss [chan_lt] >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM])) >> strip_tac >>
  asm_rewrite_tac [] >> simp_tac kss [pairTheory.UNCURRY_DEF, LET_THM]) >>> HEADGOAL
  (`sample src off st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 0 opa px py =
     n2w (MIN ((chan T0 0 * opa + 127) DIV 255) ((chan T0 3 * opa + 127) DIV 255) +
          256 * MIN ((chan T0 1 * opa + 127) DIV 255) ((chan T0 3 * opa + 127) DIV 255) +
          65536 * MIN ((chan T0 2 * opa + 127) DIV 255) ((chan T0 3 * opa + 127) DIV 255) +
          16777216 * ((chan T0 3 * opa + 127) DIV 255))` by
     (simp_tac std_ss [sample_def, LET_THM, Abbr `u`, Abbr `v`, Abbr `T0`] >> simp[]) >>
  qpat_x_assum `f = 0` SUBST_ALL_TAC >> asm_rewrite_tac []) >>> HEADGOAL
  (qexists_tac `(5 =+ r'' 5 + 15w) r''` >> simp_tac kss [Abbr `TH`, gpuMachineTheory.thread_component_equality] >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >> fs[]) >>> HEADGOAL
  (simp_tac kss [pairTheory.UNCURRY_DEF, LET_THM] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >> rpt strip_tac >> rw[] >> fs[]));


(* ---- A glyph: the coverage looked up in the atlas, the colour scaled by it ---- *)
val tint_mono = prove(``(a:num) <= b ==> (a * k + 127) DIV 255 <= (b * k + 127) DIV 255``,
  strip_tac >> irule DIV_LE_MONOTONE >> simp[]);
val tint_eq = prove(``tint c cov = n2w ((chan c 0 * cov + 127) DIV 255 + 256 * ((chan c 1 * cov + 127) DIV 255) +
     65536 * ((chan c 2 * cov + 127) DIV 255) + 16777216 * ((chan c 3 * cov + 127) DIV 255))``, simp[tint_def]);
val premul_tint = prove(``premul c /\ cov <= 255 ==> premul (tint c cov)``,
  strip_tac >>
  `!i. (chan c i * cov + 127) DIV 255 < 256` by (gen_tac >> irule opa_lt >> simp[chan_lt]) >>
  rewrite_tac[tint_eq] >>
  qabbrev_tac `s0 = (chan c 0 * cov + 127) DIV 255` >> qabbrev_tac `s1 = (chan c 1 * cov + 127) DIV 255` >>
  qabbrev_tac `s2 = (chan c 2 * cov + 127) DIV 255` >> qabbrev_tac `s3 = (chan c 3 * cov + 127) DIV 255` >>
  `s0 < 256 /\ s1 < 256 /\ s2 < 256 /\ s3 < 256` by simp[Abbr `s0`, Abbr `s1`, Abbr `s2`, Abbr `s3`] >>
  `s0 <= s3 /\ s1 <= s3 /\ s2 <= s3` by (rpt conj_tac >> unabbrev_all_tac >> irule tint_mono >> fs[premul_def]) >>
  mp_tac (INST [``a:num`` |-> ``s0:num``, ``b:num`` |-> ``s1:num``, ``c:num`` |-> ``s2:num``, ``d:num`` |-> ``s3:num``] chan_pack) >>
  asm_simp_tac std_ss [premul_def]);
val tint_run = prove(``th.regs 0 = c /\ premul c /\ th.regs 31 = n2w cov /\ cov <= 255 /\ th.regs 4 = n2w mode /\ mode <= 1 ==>
    ?r'. bexec rk_tint env th m = (th with regs := r', m) /\ r' 3 = paint mode (tint c cov) (th.regs 3) /\
      !r. r < 28 /\ r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 ==> r' r = th.regs r``,
  (strip_tac >>
  map_every (fn i => mp_tac (INST [``c:num`` |-> Term [QUOTE ("chan (c:word32) " ^ i)], ``o':num`` |-> ``cov:num``] opa_lt) >> (impl_tac >- simp[chan_lt]) >> strip_tac) ["0", "1", "2", "3"] >>
  `!x. x < 256 ==> udiv (n2w x * n2w cov + 127w) (255w : word32) = n2w ((x * cov + 127) DIV 255)` by (rpt strip_tac >> irule opa_w >> simp[])) >>
  (rewrite_tac[rk_tint_def] >> asm_simp_tac kss run_rw2 >> CONV_TAC evc >> asm_simp_tac kss (combinTheory.APPLY_UPDATE_THM :: wordsTheory.SHIFT_ZERO :: chan_ws)) >>
  (asm_simp_tac kss [chan_lt, combinTheory.APPLY_UPDATE_THM, pack4]) >>
  (`premul (tint c cov)` by (irule premul_tint >> simp[]) >> qpat_x_assum `premul (tint _ _)` mp_tac >> rewrite_tac[tint_eq] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `bexec rk_paint env TH m` >>
  qspecl_then [`TH.regs 0`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >> asm_simp_tac kss [Abbr `TH`]) >>
  (qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, tint_eq] >> rpt strip_tac >> rw[] >> decide_tac));
val shamt = prove(``k < 4 ==> (n2w (8 * k) && 31w : word32) = n2w (8 * k)``,
  strip_tac >> `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> rw[] >> EVAL_TAC);
val glyph_run = prove(``cmdbuf env m cw /\ ^FILLH /\ th.regs 5 = n2w pc /\ pc + 10 <= LENGTH cw /\
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ px < 2048 /\ py < 2048 /\ th.regs 4 = n2w mode /\ mode <= 1 /\
    EL (pc + 1) cw = n2w off /\ EL (pc + 2) cw = n2w st /\ EL (pc + 3) cw = n2w gx /\ EL (pc + 4) cw = n2w gy /\
    EL (pc + 5) cw = n2w gw /\ EL (pc + 6) cw = n2w gh /\ EL (pc + 7) cw = n2w dx /\ EL (pc + 8) cw = n2w dy /\ EL (pc + 9) cw = c /\
    premul c /\ glyph_ok st gx gy gw gh dx dy /\ off + (gy + gh - 1) * st + (gx + gw - 1) DIV 4 < LENGTH src ==>
    ?r'. bexec rk_glyph env th m = (th with regs := r', m) /\
      r' 3 = (if dx <= px /\ px < dx + gw /\ dy <= py /\ py < dy + gh then
                paint mode (tint (fill src g px py c) (coverage src off st (gx + px - dx) (gy + py - dy))) (th.regs 3) else th.regs 3) /\
      r' 5 = n2w (pc + 10) /\
      !r. r < 28 /\ r <> 0 /\ r <> 1 /\ r <> 2 /\ r <> 3 /\ r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 ==> r' r = th.regs r``,
  (strip_tac >>
  `!x y. x <= gx + gw - 1 /\ y <= gy + gh - 1 ==> off + (y * st + x DIV 4) < LENGTH src` by
     (rpt strip_tac >> `y * st <= (gy + gh - 1) * st` by simp[] >> `x DIV 4 <= (gx + gw - 1) DIV 4` by simp[DIV_LE_MONOTONE] >> decide_tac) >>
  qpat_x_assum `glyph_ok _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [glyph_ok_def, max_side_def, max_rows_def]) >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`, `pc + 5`, `pc + 6`, `pc + 7`, `pc + 8`, `pc + 9`]) >>
  (asm_simp_tac kss (rk_glyph_def :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w, b2w_and, b2w_ne] >>
  `dx < 4294967296 /\ dy < 4294967296 /\ dx + gw < 4294967296 /\ dy + gh < 4294967296 /\ px < 4294967296 /\ py < 4294967296` by decide_tac >>
  asm_simp_tac kss [if_and, if_ne, ls_w, lo_w] >> rewrite_tac [GSYM CONJ_ASSOC]) >>
  (Cases_on `dx <= px /\ px < dx + gw /\ dy <= py /\ py < dy + gh` >> asm_rewrite_tac [])
  >| [(pop_assum strip_assume_tac >> dofill >>
  `n2w gx + (n2w px - n2w dx) = (n2w (gx + (px - dx)) : word32) /\ n2w gy + (n2w py - n2w dy) = (n2w (gy + (py - dy)) : word32)` by
     simp[sub_w, wordsTheory.word_add_n2w] >>
  qabbrev_tac `u = gx + (px - dx)` >> qabbrev_tac `v = gy + (py - dy)` >>
  `u <= gx + gw - 1 /\ v <= gy + gh - 1 /\ u < 8192 /\ v < 65536` by (unabbrev_all_tac >> decide_tac) >>
  `udiv (n2w u) (4w : word32) = n2w (u DIV 4) /\ urem (n2w u) (4w : word32) = n2w (u MOD 4) /\ u MOD 4 < 4` by simp[udiv_n2w, urem_n2w] >>
  `off + (v * st + u DIV 4) < LENGTH src` by (qpat_x_assum `!x y. _ ==> off + _ < LENGTH src` irule >> simp[]) >>
  mp_tac (Q.INST [`j` |-> `off + (v * st + u DIV 4)`] load_src) >> (impl_tac >- simp[]) >> strip_tac >>
  `gx + px - dx = u /\ gy + py - dy = v` by (unabbrev_all_tac >> decide_tac) >> asm_rewrite_tac []) >>
       (`w2n (n2w (8 * (u MOD 4)) : word32) = 8 * (u MOD 4)` by simp[] >> asm_simp_tac kss (wordsTheory.word_mul_n2w :: wordsTheory.word_add_n2w :: run_rw2) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w, shamt, wordsTheory.SHIFT_ZERO, chan_w] >> asm_simp_tac kss [chan_w]) >>
       (qmatch_goalsub_abbrev_tac `bexec rk_tint env TH m` >>
  qspecl_then [`TH`, `fill src g px py c`, `chan (EL (off + (v * st + u DIV 4)) src) (u MOD 4)`, `mode`, `env`, `m`] mp_tac
    (Q.GENL [`th`, `c`, `cov`, `mode`, `env`, `m`] tint_run) >>
  (impl_tac >- (asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, chan_le, premul_fill])) >> strip_tac >> asm_rewrite_tac [] >>
  simp_tac kss [pairTheory.UNCURRY_DEF, LET_THM]) >>
       (`coverage src off st u v = chan (EL (off + (v * st + u DIV 4)) src) (u MOD 4)` by simp[coverage_def] >>
  asm_rewrite_tac [] >>
  qexists_tac `(5 =+ r'' 5 + 10w) r''` >> simp_tac kss [Abbr `TH`, gpuMachineTheory.thread_component_equality] >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >> fs[] >> rewrite_tac[combinTheory.APPLY_UPDATE_THM] >> rpt (IF_CASES_TAC >- fs[]) >> rewrite_tac[]),
      (simp_tac kss [pairTheory.UNCURRY_DEF, LET_THM] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >> rpt strip_tac >> rw[] >> fs[] >> rewrite_tac[combinTheory.APPLY_UPDATE_THM] >> rpt (IF_CASES_TAC >- fs[]) >> rewrite_tac[])]);

(* ---- A shape: a triangle added, and the shape painted by the share of its samples ---- *)

val cover_run = prove(``cmdbuf env m cw /\ th.regs 5 = n2w pc /\ pc + 8 <= LENGTH cw /\ th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\
    px < 2048 /\ py < 2048 /\ th.regs 86 = smask sh /\ rule <= 1 /\ EL (pc + 1) cw = n2w rule /\
    EL (pc + 2) cw = n2w x0 /\ EL (pc + 3) cw = n2w y0 /\ EL (pc + 4) cw = n2w x1 /\ EL (pc + 5) cw = n2w y1 /\ EL (pc + 6) cw = n2w x2 /\ EL (pc + 7) cw = n2w y2 /\
    x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 ==>
  ?r'. bexec rk_cover env th m = (th with regs := r', m) /\
       r' 86 = smask (\i. if rule = 0 then sh i \/ scovers x0 y0 x1 y1 x2 y2 px py i else sh i <> scovers x0 y0 x1 y1 x2 y2 px py i) /\
       r' 5 = n2w (pc + 8) /\
       !r. ~(5 <= r /\ r <= 9) /\ ~(12 <= r /\ r <= 15) /\ ~(86 <= r /\ r <= 100) ==> r' r = th.regs r``,
  strip_tac >>
  map_every (fn k => mp_tac (Q.INST [`j` |-> k] load_cmd) >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac)
    [`pc + 1`, `pc + 2`, `pc + 3`, `pc + 4`, `pc + 5`, `pc + 6`, `pc + 7`] >>
  asm_simp_tac kss (rk_cover_def :: wordsTheory.word_add_n2w :: run_rw3) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  qmatch_goalsub_abbrev_tac `bexec rk_wound env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] wound_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >> asm_simp_tac kss [pairTheory.UNCURRY_DEF] >>
  `r' 5 = n2w pc` by (qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `5` mp_tac) >> asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  asm_simp_tac kss [Abbr `TH`, wordsTheory.word_add_n2w] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> `5 <> r /\ 6 <> r /\ 7 <> r /\ 8 <> r /\ 9 <> r /\ 12 <> r /\ 13 <> r /\ 87 <> r` by decide_tac >>
  qpat_x_assum `!r. _ ==> r' r = _` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]);
val share_lt = prove(``(x:num) < 256 /\ n <= 16 ==> (x * n + 8) DIV 16 < 256``,
  strip_tac >> `x * n <= 255 * 16` by (irule LESS_MONO_MULT2 >> decide_tac) >> simp[DIV_LT_X] >> decide_tac);
val share_w = prove(``(x:num) < 256 /\ n <= 16 ==> udiv (n2w x * n2w n + 8w) (16w : word32) = n2w ((x * n + 8) DIV 16)``,
  strip_tac >> `x * n <= 255 * 16` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  rewrite_tac[wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >> irule udiv_n2w >> decide_tac);
val share_mono = prove(``(a:num) <= b ==> (a * k + 8) DIV 16 <= (b * k + 8) DIV 16``, strip_tac >> irule DIV_LE_MONOTONE >> simp[]);
val share_eq = prove(``share c n = n2w ((chan c 0 * n + 8) DIV 16 + 256 * ((chan c 1 * n + 8) DIV 16) +
     65536 * ((chan c 2 * n + 8) DIV 16) + 16777216 * ((chan c 3 * n + 8) DIV 16))``, simp[share_def]);
val premul_share = prove(``premul c /\ n <= 16 ==> premul (share c n)``,
  strip_tac >> `!i. (chan c i * n + 8) DIV 16 < 256` by (gen_tac >> irule share_lt >> simp[chan_lt]) >> rewrite_tac[share_eq] >>
  qabbrev_tac `s0 = (chan c 0 * n + 8) DIV 16` >> qabbrev_tac `s1 = (chan c 1 * n + 8) DIV 16` >>
  qabbrev_tac `s2 = (chan c 2 * n + 8) DIV 16` >> qabbrev_tac `s3 = (chan c 3 * n + 8) DIV 16` >>
  `s0 < 256 /\ s1 < 256 /\ s2 < 256 /\ s3 < 256` by simp[Abbr `s0`, Abbr `s1`, Abbr `s2`, Abbr `s3`] >>
  `s0 <= s3 /\ s1 <= s3 /\ s2 <= s3` by (rpt conj_tac >> unabbrev_all_tac >> irule share_mono >> fs[premul_def]) >>
  mp_tac (INST [``a:num`` |-> ``s0:num``, ``b:num`` |-> ``s1:num``, ``c:num`` |-> ``s2:num``, ``d:num`` |-> ``s3:num``] chan_pack) >>
  asm_simp_tac std_ss [premul_def]);
val shade16_run = prove(``th.regs 0 = c /\ premul c /\ th.regs 86 = smask sh /\ th.regs 4 = n2w mode /\ mode <= 1 ==>
    ?r'. bexec rk_shade16 env th m = (th with regs := r', m) /\ r' 3 = paint mode (share c (scount sh)) (th.regs 3) /\
      !r. 3 < r /\ r <> 31 /\ ~(46 <= r /\ r <= 49) ==> r' r = th.regs r``,
  strip_tac >> assume_tac count_le >> qabbrev_tac `n = scount sh` >>
  `!i. udiv (n2w (chan c i) * n2w n + 8w) (16w : word32) = n2w ((chan c i * n + 8) DIV 16) /\ (chan c i * n + 8) DIV 16 < 256` by
     (gen_tac >> conj_tac >| [irule share_w, irule share_lt] >> simp[chan_lt]) >>
  rewrite_tac[rk_shade16_def] >> asm_simp_tac kss run_rw2 >> CONV_TAC evc >> asm_simp_tac kss [bits_sum] >>
  asm_simp_tac kss (combinTheory.APPLY_UPDATE_THM :: wordsTheory.SHIFT_ZERO :: chan_ws) >>
  asm_simp_tac kss [chan_lt, combinTheory.APPLY_UPDATE_THM, pack4] >>
  `premul (share c n)` by (irule premul_share >> simp[]) >> qpat_x_assum `premul (share _ _)` mp_tac >> rewrite_tac[share_eq] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `bexec rk_paint env TH m` >>
  qspecl_then [`TH.regs 0`, `TH`, `mode`, `m`, `env`] mp_tac (Q.GENL [`c`, `th`, `mode`, `m`, `env`] paint_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >> asm_simp_tac kss [Abbr `TH`] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, share_eq] >> rpt strip_tac >>
  `r <> 1 /\ r <> 2 /\ r <> 3 /\ 0 <> r /\ 31 <> r /\ 46 <> r /\ 47 <> r /\ 48 <> r /\ 49 <> r` by decide_tac >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]);
val clp_and = prove(``(((if cl then 1w else 0w : word32) && b2w q) <> 0w) <=> cl /\ q``, Cases_on `cl` >> Cases_on `q` >> rewrite_tac[b2w_def] >> EVAL_TAC);
val shape_run = prove(``cmdbuf env m cw /\ ^FILLH /\ th.regs 5 = n2w pc /\ pc + 2 <= LENGTH cw /\ px < 2048 /\ py < 2048 /\
    th.regs 85 = (if cl then 1w else 0w) /\ th.regs 86 = smask sh /\ th.regs 4 = n2w mode /\ mode <= 1 /\ premul (EL (pc + 1) cw) ==>
  ?r'. bexec rk_shape env th m = (th with regs := r', m) /\
       r' 3 = (if cl /\ 0 < scount sh then paint mode (share (fill src g px py (EL (pc + 1) cw)) (scount sh)) (th.regs 3) else th.regs 3) /\
       r' 5 = n2w (pc + 2) /\ r' 86 = 0w /\
       !r. 3 < r /\ r <> 5 /\ r <> 31 /\ ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) /\ r <> 86 ==> r' r = th.regs r``,
  strip_tac >> `pc + 1 < LENGTH cw` by decide_tac >> drule_all load_cmd >> strip_tac >>
  asm_simp_tac kss (rk_shape_def :: wordsTheory.word_add_n2w :: run_rw) >> CONV_TAC evc >>
  asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w] >> rewrite_tac[clp_and, mask_ne] >>
  Cases_on `cl /\ 0 < scount sh` >> asm_rewrite_tac[] >| [
    dofill >> qmatch_goalsub_abbrev_tac `bexec rk_shade16 env TH m` >>
    qspecl_then [`TH`, `TH.regs 0`] mp_tac (Q.GENL [`th`, `c`] shade16_run) >>
    (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, premul_fill]) >> strip_tac >> asm_simp_tac kss [Abbr `TH`] >>
    qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
    asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w],
    simp_tac kss [] >> qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
    asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, wordsTheory.word_add_n2w]] >>
  rpt strip_tac >> `0 <> r /\ r <> 0 /\ r <> 2 /\ 5 <> r /\ 86 <> r` by decide_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM]);

(* ---- One command ---- *)

val enc_def = Define `
  enc (Clear c) = [1w; c] /\
  enc (Rect x0 y0 x1 y1 c) = [2w; n2w x0; n2w y0; n2w x1; n2w y1; c] /\
  enc (Tri x0 y0 x1 y1 x2 y2 c) = [3w; n2w x0; n2w y0; n2w x1; n2w y1; n2w x2; n2w y2; c] /\
  enc (Blend m) = [4w; n2w m] /\
  enc (Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa) =
    [5w; n2w off; n2w iw; n2w ih; n2w st; n2w dx0; n2w dy0; n2w dx1; n2w dy1; n2w sx0; n2w sy0; n2w sx1; n2w sy1; n2w f; n2w opa] /\
  enc (Glyph off st gx gy gw gh dx dy c) = [6w; n2w off; n2w st; n2w gx; n2w gy; n2w gw; n2w gh; n2w dx; n2w dy; c] /\
  enc (Paint k off n a b c d toff tn) = [7w; n2w k; n2w off; n2w n; n2w a; n2w b; n2w c; n2w d; n2w toff; n2w tn] /\
  enc (Clip x0 y0 x1 y1) = [8w; n2w x0; n2w y0; n2w x1; n2w y1] /\
  enc (Cover rule x0 y0 x1 y1 x2 y2) = [9w; n2w rule; n2w x0; n2w y0; n2w x1; n2w y1; n2w x2; n2w y2] /\
  enc (Shape c) = [10w; c] : word32 list`;
val cmd_ok_def = Define `
  cmd_ok (Clear c) = premul c /\
  cmd_ok (Rect x0 y0 x1 y1 c) = (x0 <= 2048 /\ y0 <= 2048 /\ x1 <= 2048 /\ y1 <= 2048 /\ premul c) /\
  cmd_ok (Tri x0 y0 x1 y1 x2 y2 c) = (x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768 /\ premul c) /\
  cmd_ok (Blend m) = (m <= 1) /\
  cmd_ok (Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa) =
    (image_ok iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa /\ off < 4294967296) /\
  cmd_ok (Glyph off st gx gy gw gh dx dy c) = (glyph_ok st gx gy gw gh dx dy /\ premul c /\ off < 4294967296) /\
  cmd_ok (Paint k off n a b c d toff tn) = (paint_ok k off n a b c d toff tn /\ EVERY (\v. v < 4294967296) [k; off; n; a; b; c; d; toff; tn]) /\
  cmd_ok (Clip x0 y0 x1 y1) = (x0 <= 2048 /\ y0 <= 2048 /\ x1 <= 2048 /\ y1 <= 2048) /\
  cmd_ok (Cover rule x0 y0 x1 y1 x2 y2) =
    (rule <= 1 /\ x0 < 32768 /\ y0 < 32768 /\ x1 < 32768 /\ y1 < 32768 /\ x2 < 32768 /\ y2 < 32768) /\
  cmd_ok (Shape c) = premul c`;
val pixst_def = Define `
  pixst th px py pc p mode <=>
    th.regs 10 = n2w px /\ th.regs 11 = n2w py /\ th.regs 17 = n2w (16 * px + 8) /\ th.regs 16 = n2w (16 * py + 8) /\
    th.regs 5 = n2w pc /\ th.regs 3 = p /\ th.regs 4 = n2w mode`;
val cstep_mode = prove(``cmd_ok c /\ mode <= 1 ==> FST (SND (cstep src px py (p, mode, g) c)) <= 1``,
  Cases_on `c` >> PairCases_on `g` >> rw[cstep_def, cmd_ok_def]);
fun steptac part n =
  rewrite_tac [enc_def, cmd_ok_def, listTheory.LENGTH] >> CONV_TAC evc >> strip_tac >>
  map_every (fn k => qpat_assum `!i. i < _ ==> EL (pc + i) cw = _` (qspec_then [QUOTE (Int.toString k)] (assume_tac o SIMP_RULE (srw_ss()) [])))
    (List.tabulate (n, fn k => k)) >>
  mp_tac (Q.INST [`j` |-> `pc`] load_cmd) >> (impl_tac >- (asm_simp_tac std_ss [] >> decide_tac)) >> strip_tac >>
  qpat_x_assum `pixst _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [pixst_def]) >>
  asm_simp_tac kss (rk_step_def :: run_rw3) >> CONV_TAC evc >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM] >>
  CONV_TAC evc >> simp_tac kss [];
val fill_keep = `!r. 52 <= r /\ r <= 60 ==> r' r = th.regs r` by (rpt strip_tac >>
     qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >> `18 <> r` by decide_tac >>
     simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac []) >>
  `fillst (th with regs := r') src g` by (match_mp_tac fillst_frame >> asm_rewrite_tac []) >>
  `r' 85 = th.regs 85` by (qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `85` mp_tac) >> (impl_tac >- decide_tac) >>
     simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  `r' 86 = th.regs 86` by (qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `86` mp_tac) >> (impl_tac >- decide_tac) >>
     simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]);
(* A draw outside the clip: only the program counter moves. *)
val clipped =
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, cstep_def, wordsTheory.word_add_n2w, pixst_def, fillst_upd, fillst_same] >>
  rpt strip_tac >> `18 <> r /\ 5 <> r` by decide_tac >> asm_rewrite_tac [];
fun steptac2 part =
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] part) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, fillst_upd, fillst_same]) >> strip_tac >> fill_keep >>
  asm_simp_tac kss [Abbr `TH`] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, cstep_def, wordsTheory.word_add_n2w, pixst_def] >>
  rpt strip_tac >> qpat_x_assum `!r. r <> _ /\ _ ==> _` (qspec_then `r` mp_tac) >>
  (impl_tac >- decide_tac) >> `18 <> r` by decide_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM];
fun step_tm c = ``cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) [^c] /\ pixst th px py pc p mode /\ fillst th src g /\
    th.regs 85 = (if cl then 1w else 0w) /\ th.regs 86 = smask sh /\ bound env 1 = 255 /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok ^c /\
    pc + LENGTH (enc ^c) <= LENGTH cw /\ (!i. i < LENGTH (enc ^c) ==> EL (pc + i) cw = EL i (enc ^c)) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc ^c)) (FST (cstep src px py (p, mode, g, cl, sh) ^c))
           (FST (SND (cstep src px py (p, mode, g, cl, sh) ^c))) /\
         fillst (th with regs := r') src (FST (SND (SND (cstep src px py (p, mode, g, cl, sh) ^c)))) /\
         r' 85 = (if FST (SND (SND (SND (cstep src px py (p, mode, g, cl, sh) ^c)))) then 1w else 0w) /\
         r' 86 = smask (SND (SND (SND (SND (cstep src px py (p, mode, g, cl, sh) ^c))))) /\
         !r. 18 < r /\ r < 28 ==> r' r = th.regs r``;
val step_clear = prove(step_tm ``Clear col``,
  Cases_on `cl` >| [steptac clear_run 2 >> steptac2 clear_run, steptac clear_run 2 >> clipped]);
val step_blend = prove(step_tm ``Blend md``,
  steptac blend_run 2 >> steptac2 blend_run);
val step_rect = prove(step_tm ``Rect x0 y0 x1 y1 col``,
  Cases_on `cl` >| [steptac rect_run 6 >> steptac2 rect_run, steptac rect_run 6 >> clipped]);
val step_tri = prove(step_tm ``Tri x0 y0 x1 y1 x2 y2 col``,
  Cases_on `cl` >| [steptac tri_run 8 >> steptac2 tri_run, steptac tri_run 8 >> clipped]);

val kwrites_def = Define `
  (kwrites (Set r e) = [r]) /\ (kwrites (Load r sp e) = [r]) /\ (kwrites (Seq a b) = kwrites a ++ kwrites b) /\
  (kwrites (If e a b) = kwrites a ++ kwrites b) /\ (kwrites (Loop r k s) = r :: kwrites s) /\
  (kwrites Skip = [] : num list) /\ (kwrites Barrier = []) /\ (kwrites (Store sp e1 e2) = []) /\ (kwrites (Atomic op sp e1 e2) = [])`;
val liter_keep = prove(``!k i p. (!th m. (FST (f (th, m))).regs x = th.regs x) /\ r <> x ==>
    (FST (liter r f k i p)).regs x = (FST p).regs x``,
  Induct >> rpt strip_tac >- (Cases_on `p` >> rewrite_tac[liter_def]) >>
  Cases_on `p` >> rewrite_tac[liter_def] >>
  first_x_assum (qspecl_then [`i + 1`, `f (setreg r (n2w i) q, r')`] mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[] >> simp[setreg_def, combinTheory.APPLY_UPDATE_THM]);
val wr_keep = prove(``!s env th m x. ~MEM x (kwrites s) ==> (FST (bexec s env th m)).regs x = th.regs x``,
  Induct >> rpt gen_tac >> simp_tac std_ss [kwrites_def, listTheory.MEM, listTheory.MEM_APPEND, bexec_def] >> rpt strip_tac >>
  rpt (CASE_TAC >> simp_tac std_ss []) >> fs[setreg_def, combinTheory.APPLY_UPDATE_THM] >> FIRST (map (fn t => t >> NO_TAC) [
  Cases_on `bexec s env th m` >> simp_tac std_ss [LET_THM, pairTheory.UNCURRY_DEF] >>
      first_x_assum (qspecl_then [`env`, `q`, `r`, `x`] mp_tac) >> first_x_assum (qspecl_then [`env`, `th`, `m`, `x`] mp_tac) >>
      asm_simp_tac std_ss [],
  rw[] >> fs[],
  qspecl_then [`bound env n`, `0`, `(th, m)`] mp_tac (Q.INST [`f` |-> `\(th, m). bexec s env th m`, `r` |-> `n0`] liter_keep) >>
  simp_tac std_ss [pairTheory.UNCURRY_DEF] >> (impl_tac >- (rw[] >> fs[])) >> simp_tac std_ss []]));
fun wkeep part = `!r. 52 <= r /\ r <= 60 ==> r' r = th.regs r` by (rpt strip_tac >>
     `~MEM r (kwrites ^part)` by (strip_tac >>
        imp_res_tac (REWRITE_RULE [listTheory.EVERY_MEM] (EQT_ELIM (EVAL ``EVERY (\x. x < 52 \/ 60 < x) (kwrites ^part)``))) >>
        fs[]) >>
     `18 <> r` by decide_tac >>
     qspecl_then [`^part`, `env`, `TH`, `m`, `r`] mp_tac wr_keep >> asm_rewrite_tac[] >>
     simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac []) >>
  `fillst (th with regs := r') src g` by (match_mp_tac fillst_frame >> asm_rewrite_tac []) >>
  `r' 85 = th.regs 85` by (
     qspecl_then [`^part`, `env`, `TH`, `m`, `85`] mp_tac wr_keep >>
     (impl_tac >- ACCEPT_TAC (EQT_ELIM (EVAL ``~MEM 85 (kwrites ^part)``))) >> asm_rewrite_tac[] >>
     simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac []) >>
  `r' 86 = th.regs 86` by (
     qspecl_then [`^part`, `env`, `TH`, `m`, `86`] mp_tac wr_keep >>
     (impl_tac >- ACCEPT_TAC (EQT_ELIM (EVAL ``~MEM 86 (kwrites ^part)``))) >> asm_rewrite_tac[] >>
     simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac []);

val IMG = ``Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa``;
val step_image = prove(step_tm IMG,
  Cases_on `cl` >| [
  rewrite_tac [srcs_ok_def, listTheory.EVERY_DEF] >> simp_tac std_ss [] >> steptac image_run 15 >>
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] image_run) >>
  (impl_tac >- (asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> fs[image_ok_def])) >> strip_tac >> wkeep ``rk_image`` >> asm_simp_tac kss [Abbr `TH`] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, cstep_def, wordsTheory.word_add_n2w, pixst_def] >>
  rpt strip_tac >> qpat_x_assum `!r. r < 28 /\ _ ==> _` (qspec_then `r` mp_tac) >>
  (impl_tac >- decide_tac) >> `18 <> r` by decide_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM],
  steptac image_run 15 >> clipped]);

val GLY = ``Glyph off st gx gy gw gh dx dy col``;
val step_glyph = prove(step_tm GLY,
  Cases_on `cl` >| [
  rewrite_tac [srcs_ok_def, listTheory.EVERY_DEF] >> simp_tac std_ss [] >> steptac glyph_run 10 >>
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`, `c` |-> `col`] glyph_run) >>
  (impl_tac >- (asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, fillst_upd, fillst_same] >> fs[glyph_ok_def])) >> strip_tac >> wkeep ``rk_glyph`` >> asm_simp_tac kss [Abbr `TH`] >>
  qmatch_goalsub_abbrev_tac `th with regs := RR` >> qexists_tac `RR` >>
  asm_simp_tac kss [Abbr `RR`, combinTheory.APPLY_UPDATE_THM, cstep_def, wordsTheory.word_add_n2w, pixst_def] >>
  rpt strip_tac >> qpat_x_assum `!r. r < 28 /\ _ ==> _` (qspec_then `r` mp_tac) >>
  (impl_tac >- decide_tac) >> `18 <> r` by decide_tac >> asm_simp_tac kss [combinTheory.APPLY_UPDATE_THM],
  steptac glyph_run 10 >> clipped]);

val PNT = ``Paint k off n a b c d toff tn``;
val step_paint = prove(step_tm PNT,
  rewrite_tac [srcs_ok_def, listTheory.EVERY_DEF] >> simp_tac std_ss [] >> steptac paintcmd_run 10 >>
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] paintcmd_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  `!r. r <> 5 /\ r <> 18 /\ ~(52 <= r /\ r <= 60) ==> r' r = th.regs r` by (rpt strip_tac >>
     qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >>
     `18 <> r` by decide_tac >> asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  asm_simp_tac kss [Abbr `TH`] >> qexists_tac `r'` >>
  asm_simp_tac kss [cstep_def, pixst_def, fillst_def, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> fs[] >> first_x_assum irule >> decide_tac);

val step_clip = prove(step_tm ``Clip x0 y0 x1 y1``,
  steptac clip_run 5 >>
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] clip_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  `!r. r <> 5 /\ r <> 6 /\ r <> 7 /\ r <> 8 /\ r <> 9 /\ r <> 18 /\ r <> 85 ==> r' r = th.regs r` by (rpt strip_tac >>
     qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >>
     `18 <> r` by decide_tac >> asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  `fillst (th with regs := r') src g` by (match_mp_tac fillst_frame >> asm_rewrite_tac [] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac) >>
  asm_simp_tac kss [Abbr `TH`] >> qexists_tac `r'` >> asm_simp_tac kss [cstep_def, pixst_def, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> first_x_assum irule >> decide_tac);

val keeps86 = `fillst (th with regs := r') src g` by (match_mp_tac fillst_frame >> asm_rewrite_tac [] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac) >>
  asm_simp_tac kss [Abbr `TH`] >> qexists_tac `r'` >> asm_simp_tac kss [cstep_def, pixst_def, wordsTheory.word_add_n2w, mask_none, combinTheory.APPLY_UPDATE_THM] >>
  rpt strip_tac >> first_x_assum irule >> decide_tac;
val step_cover = prove(step_tm ``Cover rule x0 y0 x1 y1 x2 y2``,
  steptac cover_run 8 >>
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] cover_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  `!r. ~(5 <= r /\ r <= 9) /\ ~(12 <= r /\ r <= 15) /\ r <> 18 /\ ~(86 <= r /\ r <= 100) ==> r' r = th.regs r` by (rpt strip_tac >>
     qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >>
     `18 <> r` by decide_tac >> asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  keeps86);
val step_shape = prove(step_tm ``Shape col``,
  steptac shape_run 2 >>
  qmatch_goalsub_abbrev_tac `bexec _ env TH m` >> mp_tac (Q.INST [`th` |-> `TH`] shape_run) >>
  (impl_tac >- asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM, fillst_upd, fillst_same]) >> strip_tac >>
  `!r. 3 < r /\ r <> 5 /\ r <> 18 /\ r <> 31 /\ ~(46 <= r /\ r <= 49) /\ ~(61 <= r /\ r <= 84) /\ r <> 86 ==> r' r = th.regs r` by (rpt strip_tac >>
     qpat_x_assum `!r. _ ==> r' r = TH.regs r` (qspec_then `r` mp_tac) >> (impl_tac >- decide_tac) >>
     `18 <> r` by decide_tac >> asm_simp_tac kss [Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  keeps86);

(* The paint, the clip and the shape: what a step keeps in registers 52 to 60, 85 and 86. *)
val gst_def = Define `gst th src (g : num list # bool # (num -> bool)) <=>
  fillst th src (FST g) /\ th.regs 85 = (if FST (SND g) then 1w else 0w) /\ th.regs 86 = smask (SND (SND g))`;

(* One step of the loop: the command at pc, whichever it is, done as the specification's cstep does it. *)
val step_run = prove(``cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) [c] /\ pixst th px py pc p mode /\ gst th src g /\
    bound env 1 = 255 /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmd_ok c /\
    pc + LENGTH (enc c) <= LENGTH cw /\ (!i. i < LENGTH (enc c) ==> EL (pc + i) cw = EL i (enc c)) ==>
    ?r'. bexec rk_step env th m = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + LENGTH (enc c)) (FST (cstep src px py (p, mode, g) c))
           (FST (SND (cstep src px py (p, mode, g) c))) /\
         gst (th with regs := r') src (SND (SND (cstep src px py (p, mode, g) c))) /\
         !r. 18 < r /\ r < 28 ==> r' r = th.regs r``,
  PairCases_on `g` >> simp_tac kss [gst_def] >> rewrite_tac [GSYM CONJ_ASSOC] >>
  Cases_on `c` >> FIRST (map MATCH_ACCEPT_TAC
    [step_clear, step_blend, step_rect, step_tri, step_image, step_glyph, step_paint, step_clip, step_cover, step_shape]));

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
val srcs_cons = prove(``srcs_ok l (c :: cs) <=> srcs_ok l [c] /\ srcs_ok l cs``, simp[srcs_ok_def]);
val clen_cons = prove(``clen [] = 0 /\ clen (c :: cs) = LENGTH (enc c) + clen cs``, simp[clen_def]);
(* The loop: every command, in order, done as the specification's fold does it. *)
val fillst_setreg = prove(``~(52 <= r /\ r <= 60) ==> (fillst (setreg r v th) src g <=> fillst th src g)``,
  rw[setreg_def, fillst_upd, fillst_same]);
val gst_setreg = prove(``~(52 <= r /\ r <= 60) /\ r <> 85 /\ r <> 86 ==> (gst (setreg r v th) src g <=> gst th src g)``,
  strip_tac >> rewrite_tac [gst_def] >> qpat_x_assum `~(_ /\ _)` (fn h => rewrite_tac [MATCH_MP fillst_setreg h]) >>
  `(setreg r v th).regs 85 = th.regs 85 /\ (setreg r v th).regs 86 = th.regs 86` by simp[setreg_def, combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac []);
val loop_run = prove(``!cs pc p mode g th i. cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) cs /\ pixst th px py pc p mode /\
    gst th src g /\ bound env 1 = 255 /\ px < 2048 /\ py < 2048 /\ mode <= 1 /\ cmds_at cw pc cs ==>
    ?r'. liter 22 (\(th, m). bexec rk_step env th m) (LENGTH cs) i (th, m) = (th with regs := r', m) /\
         pixst (th with regs := r') px py (pc + clen cs) (FST (FOLDL (cstep src px py) (p, mode, g) cs))
           (FST (SND (FOLDL (cstep src px py) (p, mode, g) cs))) /\
         gst (th with regs := r') src (SND (SND (FOLDL (cstep src px py) (p, mode, g) cs))) /\
         !r. 18 < r /\ r < 28 /\ r <> 22 ==> r' r = th.regs r``,
  Induct >- (rw[liter_def, clen_cons] >> qexists_tac `th.regs` >>
      `th with regs := th.regs = th` by simp[gpuMachineTheory.thread_component_equality] >> asm_rewrite_tac []) >>
  rpt gen_tac >> rewrite_tac [cmds_at_def, listTheory.LENGTH, liter_def, clen_cons, listTheory.FOLDL] >> once_rewrite_tac [srcs_cons] >> strip_tac >>
  qabbrev_tac `th1 = setreg 22 (n2w i) th` >>
  `pixst th1 px py pc p mode` by simp[Abbr `th1`, pixst_setreg] >>
  `gst th1 src g` by simp[Abbr `th1`, gst_setreg] >>
  qspecl_then [`th1`, `h`] mp_tac (Q.GENL [`th`, `c`] step_run) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC))) >>
  strip_tac >> simp_tac std_ss [] >> asm_rewrite_tac [] >>
  qabbrev_tac `st = cstep src px py (p, mode, g) h` >>
  `FST (SND st) <= 1` by (simp[Abbr `st`] >> irule cstep_mode >> simp[]) >>
  `(FST st, FST (SND st), SND (SND st)) = st` by simp[] >>
  first_x_assum (qspecl_then [`pc + LENGTH (enc h)`, `FST st`, `FST (SND st)`, `SND (SND st)`, `th1 with regs := r'`, `i + 1`] mp_tac) >>
  (impl_tac >- fs[]) >> strip_tac >>
  `!a b. th1 with <|regs := a; regs := b|> = th with regs := a` by simp[Abbr `th1`, setreg_def, gpuMachineTheory.thread_component_equality] >>
  `pc + (LENGTH (enc h) + clen cs) = pc + LENGTH (enc h) + clen cs` by decide_tac >>
  qexists_tac `r''` >> fs[] >>
  rpt strip_tac >> res_tac >> fs[Abbr `th1`, setreg_def, combinTheory.APPLY_UPDATE_THM]);

val w2n_lt32 = prove(``w2n (x : word32) < 4294967296``, mp_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> simp[]);
(* A command's words by its opcode: one goal an opcode, then one for the unknown ones. *)
val by_opcode = let fun go [] = all_tac
                      | go (k :: ks) = Cases_on [QUOTE ("h = " ^ Int.toString k ^ "w")] >| [asm_simp_tac (srw_ss()) [], asm_simp_tac (srw_ss()) [] >> go ks]
                in go [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] end;
val dcmds_cons = prove(``dcmds (SUC n) ws = SOME cs ==>
   ?c rest cs'. cs = c :: cs' /\ ws = enc c ++ rest /\ cmd_ok c /\ dcmds n rest = SOME cs'``,
  simp[dcmds_def] >> Cases_on `ws` >> simp[] >> by_opcode >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  simp[enc_def, cmd_ok_def] >> fs[max_side_def, max_fixed_def, w2n_lt32]);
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
val raster_thread = prove(``cmdbuf env m cw /\ srcbuf env m src /\ srcs_ok (LENGTH src) cs /\ decode cw = SOME (w, h, cs) /\
   env.bounds = [LENGTH cs; 255] /\ 1 < LENGTH env.handles /\
   env.sizes (EL 1 env.handles) = w * h /\ th.tid = u /\ u < 4294967296 ==>
   SND (bexec raster env th m) =
     if u < w * h then (G (EL 1 env.handles) u =+ pixel src cs (u MOD w) (u DIV w) (m (G (EL 1 env.handles) u))) m else m``,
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
  `bound env 0 = LENGTH cs /\ bound env 1 = 255` by simp[bound_def] >>
  asm_rewrite_tac [] >>
  qmatch_goalsub_abbrev_tac `liter 22 _ _ 0 (TH, m)` >>
  qspecl_then [`cs`, `5`, `m (G (EL 1 env.handles) u)`, `0`, `(REPLICATE 9 0, T, (\i. F))`, `TH`, `0`]  mp_tac
    (Q.INST [`px` |-> `u MOD w`, `py` |-> `u DIV w`] loop_run) >>
  `REPLICATE 9 (0:num) = [0; 0; 0; 0; 0; 0; 0; 0; 0]` by EVAL_TAC >>
  impl_tac >- (fs[Abbr `TH`, pixst_def, gst_def, mask_none, fillst_def, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  asm_simp_tac kss [] >>
  `r' 19 = n2w u /\ r' 3 = pixel src cs (u MOD w) (u DIV w) (m (G (EL 1 env.handles) u))` by
     (fs[pixst_def, pixel_def] >> first_x_assum (qspec_then `19` mp_tac) >> simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM]) >>
  asm_simp_tac kss [] >> `TH.regs 19 = n2w u` by simp[Abbr `TH`, combinTheory.APPLY_UPDATE_THM] >> asm_simp_tac kss []);

(* ---- The dispatch ---- *)

val raster_bf = prove(``barrier_free raster``, EVAL_TAC);

(* Every thread keeps the invariant: commands as they were, the image drawn below the thread, and nothing else touched. *)
val raster_runs = prove(``decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ hc < LENGTH bufs /\ hi < LENGTH bufs /\ hc <> hi /\ hs < LENGTH bufs /\ hs <> hi /\
   LENGTH (EL hs bufs) < 4294967296 /\ srcs_ok (LENGTH (EL hs bufs)) cs /\
   EL hc bufs = cw /\ LENGTH (EL hi bufs) = w * h /\ N < 4294967296 /\
   env.handles = [hc; hi; hs] /\ env.sizes = buf_size bufs /\ env.bounds = [LENGTH cs; 255] ==>
   runs env raster_kernel N (\u (m : aloc -> word32).
     (!i. i < LENGTH cw ==> m (G hc i) = EL i cw) /\
     (!v. v < w * h ==> m (G hi v) = if v < u then pixel (EL hs bufs) cs (v MOD w) (v DIV w) (EL v (EL hi bufs)) else EL v (EL hi bufs)) /\
     (!a. (!v. a <> G hi v) ==> m a = buf_mem bufs a))``,
  rw[runs_def] >>
  qspecl_then [`raster`, `init_thread raster_kernel u`, `m`, `[]`] mp_tac bexec_steps >>
  `init_thread raster_kernel u with cont := [Run raster] = init_thread raster_kernel u`
     by simp[init_thread_def, raster_kernel_def, gpuMachineTheory.thread_component_equality] >>
  simp[raster_bf] >> strip_tac >> first_assum (irule_at Any) >> simp[] >>
  `cmdbuf env m (EL hc bufs)` by fs[cmdbuf_def, buf_size_def, gpuMachineTheory.buf_mem_def] >>
  `srcbuf env m (EL hs bufs)` by (fs[srcbuf_def, buf_size_def] >> rpt strip_tac >>
     qpat_x_assum `!a. (!v. a <> G hi v) ==> _` (qspec_then `G hs i` mp_tac) >> simp[gpuMachineTheory.buf_mem_def]) >>
  mp_tac (Q.INST [`cw` |-> `EL hc bufs`, `th` |-> `init_thread raster_kernel u`, `src` |-> `EL hs bufs`] raster_thread) >>
  (impl_tac >- fs[init_thread_def, buf_size_def]) >> disch_then SUBST1_TAC >>
  `EL 1 env.handles = hi` by (asm_rewrite_tac [] >> EVAL_TAC) >>
  asm_rewrite_tac [] >> `h * w = w * h` by simp[] >> pop_assum SUBST_ALL_TAC >>
  Cases_on `u < w * h` >> asm_rewrite_tac [] >> rw[combinTheory.APPLY_UPDATE_THM] >> metis_tac[DECIDE ``!u v:num. ~(v < u) /\ v < u + 1 ==> v = u``, DECIDE ``!u v:num. v < u ==> v < u + 1``, DECIDE ``!u:num. u < u + 1``]);

(* The raster kernel draws what the specification says: dispatched over at least one thread per pixel, on a command buffer the
   checker passes and an image of its size, it leaves every buffer as it was but the image, which becomes draw's. *)
Theorem raster_correct:
  decode cw = SOME (w, h, cs) /\ LENGTH cw < 4294967296 /\ hc < LENGTH bufs /\ hi < LENGTH bufs /\ hc <> hi /\ hs < LENGTH bufs /\ hs <> hi /\
   LENGTH (EL hs bufs) < 4294967296 /\ srcs_ok (LENGTH (EL hs bufs)) cs /\
   EL hc bufs = cw /\ LENGTH (EL hi bufs) = w * h /\ 0 < gs /\ w * h <= ngroups * gs /\ ngroups * gs < 4294967296 ==>
   dispatch raster_kernel bufs [hc; hi; hs] [LENGTH cs; 255] ngroups gs = LUPDATE (draw (EL hs bufs) w h cs (EL hi bufs)) hi bufs
Proof
  (strip_tac >> qabbrev_tac `env = denv raster_kernel bufs [hc; hi; hs] [LENGTH cs; 255] ngroups gs` >>
  qabbrev_tac `img = EL hi bufs` >>
  qabbrev_tac `Q = \u (m : aloc -> word32).
     (!i. i < LENGTH cw ==> m (G hc i) = EL i cw) /\
     (!v. v < w * h ==> m (G hi v) = if v < u then pixel (EL hs bufs) cs (v MOD w) (v DIV w) (EL v img) else EL v img) /\
     (!a. (!v. a <> G hi v) ==> m a = buf_mem bufs a)` >>
  qspecl_then [`raster_kernel`, `bufs`, `[hc; hi; hs]`, `[LENGTH cs; 255]`, `ngroups`, `gs`, `env`, `Q`]
    mp_tac (Q.GENL [`kern`, `bufs`, `handles`, `bounds`, `ngroups`, `gs`, `env`, `Q`] barrier_free_dispatch) >>
  impl_tac)
  >- (`env.handles = [hc; hi; hs] /\ env.sizes = buf_size bufs /\ env.bounds = [LENGTH cs; 255]` by simp[Abbr `env`, denv_def] >>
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
Theorem gst_setreg = gst_setreg;
