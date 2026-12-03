(* fahrdraw's binner, its parts: mn3 and mx3 (core/bins.pnk) are the least and greatest of three words, and tch, whether a command can
   touch a tile, answers ptouch: touches (fdTile) for the tile's pixel bounds, as tch is given them (touches_ptouch). *)
Theory fdBinTch
Ancestors
  panSem panLang fdCoreProg fdBinsProg fdSpec fdRaster fdTile fdBins list rich_list arithmetic
Libs
  preamble wordsLib gpuTacsLib blastLib

val flag = gpuTacsLib.flag;
val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flag];
val w2w_lemmas = map blastLib.BBLAST_PROVE [
  ``((w2w (x:word32) : word64) = 1w) = (x = 1w)``,
  ``((w2w (x:word32) : word64) = 2w) = (x = 2w)``,
  ``((w2w (x:word32) : word64) = 3w) = (x = 3w)``,
  ``((w2w (x:word32) : word64) = 4w) = (x = 4w)``,
  ``((w2w (x:word32) : word64) = 5w) = (x = 5w)``,
  ``((w2w (x:word32) : word64) = 6w) = (x = 6w)``,
  ``((w2w (x:word32) : word64) = 7w) = (x = 7w)``];
val ptouch_def = Define `
  ptouch lx hx ly hy (Clear c) = T /\
  ptouch lx hx ly hy (Blend m) = T /\
  ptouch lx hx ly hy (Rect x0 y0 x1 y1 c) = (x0 < hx /\ lx < x1 /\ y0 < hy /\ ly < y1) /\
  ptouch lx hx ly hy (Tri x0 y0 x1 y1 x2 y2 c) =
    (MIN x0 (MIN x1 x2) <= 16 * hx - 8 /\ 16 * lx + 8 <= MAX x0 (MAX x1 x2) /\
     MIN y0 (MIN y1 y2) <= 16 * hy - 8 /\ 16 * ly + 8 <= MAX y0 (MAX y1 y2)) /\
  ptouch lx hx ly hy (Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa) = (dx0 < hx /\ lx < dx1 /\ dy0 < hy /\ ly < dy1) /\
  ptouch lx hx ly hy (Glyph off st gx gy gw gh dx dy c) = (dx < hx /\ lx < dx + gw /\ dy < hy /\ ly < dy + gh) /\
  ptouch lx hx ly hy (Paint k off n a b c d toff tn) = T /\
  ptouch lx hx ly hy (Clip x0 y0 x1 y1) = T /\
  ptouch lx hx ly hy (Cover rule x0 y0 x1 y1 x2 y2) =
    (MIN x0 (MIN x1 x2) < 16 * hx /\ 16 * lx <= MAX x0 (MAX x1 x2) /\ MIN y0 (MIN y1 y2) < 16 * hy /\ 16 * ly <= MAX y0 (MAX y1 y2)) /\
  ptouch lx hx ly hy (Shape c) = T`;
val touches_ptouch = prove(``0 < ts ==> touches ts tx ty c = ptouch (tx * ts) (tx * ts + ts) (ty * ts) (ty * ts + ts) c``,
  strip_tac >> Cases_on `c` >> simp[touches_def, ptouch_def, RIGHT_ADD_DISTRIB] >>
  `16 * (tx * ts + ts - 1) + 8 = 16 * (tx * ts + ts) - 8 /\ 16 * (ty * ts + ts - 1) + 8 = 16 * (ty * ts + ts) - 8` by
    (`1 <= tx * ts + ts /\ 1 <= ty * ts + ts` by decide_tac >> decide_tac) >> simp[]);

val w2w_small = prove(``x < 4294967296 ==> (w2w (n2w x : word32) : word64) = n2w x``, rw[wordsTheory.w2w_def]);
val lo64 = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[wordsTheory.word_lo_n2w]);
val ls64 = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <=+ (n2w b : word64) <=> a <= b)``, simp[wordsTheory.word_ls_n2w]);
val shl4 = prove(``(n2w a : word64) << 4 = n2w (16 * a)``, simp[wordsTheory.word_lsl_n2w]);
val sub8 = prove(``8 <= a ==> (n2w a - 8w : word64) = n2w (a - 8)``, strip_tac >> simp[wordsTheory.n2w_sub]);
val mn3_correct = prove(``s.locals = FEMPTY |+ («x», ValWord (n2w x)) |+ («y», ValWord (n2w y)) |+ («z», ValWord (n2w z)) /\
   x < 2 ** 64 /\ y < 2 ** 64 /\ z < 2 ** 64 ==>
   evaluate (mn3_body, s) = (SOME (Return (ValWord (n2w (MIN x (MIN y z))))), s with locals := FEMPTY)``,
  strip_tac >> simp[mn3_body_def] >> rpt (CHANGED_TAC (fs (pss @ [lo64])) ORELSE IF_CASES_TAC) >>
  fs[panSemTheory.state_component_equality, MIN_DEF] >> rw[] >> fs[]);
val mx3_correct = prove(``s.locals = FEMPTY |+ («x», ValWord (n2w x)) |+ («y», ValWord (n2w y)) |+ («z», ValWord (n2w z)) /\
   x < 2 ** 64 /\ y < 2 ** 64 /\ z < 2 ** 64 ==>
   evaluate (mx3_body, s) = (SOME (Return (ValWord (n2w (MAX x (MAX y z))))), s with locals := FEMPTY)``,
  strip_tac >> simp[mx3_body_def] >> rpt (CHANGED_TAC (fs (pss @ [lo64])) ORELSE IF_CASES_TAC) >>
  fs[panSemTheory.state_component_equality, MAX_DEF] >> rw[] >> fs[]);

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
val bins_lookup = prove(``bins_in c ==>
  FLOOKUP c «mn3» = SOME ([(«x», One); («y», One); («z», One)], mn3_body, One) /\
  FLOOKUP c «mx3» = SOME ([(«x», One); («y», One); («z», One)], mx3_body, One) /\
  FLOOKUP c «tch» = SOME ([(«a», One); («op», One); («lx», One); («hx», One); («ly», One); («hy», One)], tch_body, One) /\
  FLOOKUP c «bins» = SOME ([(«k», One)], bins_body, One)``,
  rw[bins_in_def] >> first_x_assum irule >> simp[bins_code_def]);
fun mmcall body corr name = prove(Term [QUOTE ("bins_in t.code /\\ eval t e1 = SOME (ValWord (n2w x)) /\\ eval t e2 = SOME (ValWord (n2w y)) /\\\n" ^
   "  eval t e3 = SOME (ValWord (n2w z)) /\\ x < 2 ** 64 /\\ y < 2 ** 64 /\\ z < 2 ** 64 /\\ t.clock <> 0 ==>\n" ^
   "  evaluate (DecCall rt One «" ^ name ^ "» [e1; e2; e3] p1, t) =\n" ^
   "  (\\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))\n" ^
   "    (evaluate (p1, set_var rt (ValWord (n2w (" ^ body ^ "))) (t with clock := t.clock - 1)))")],
  strip_tac >> drule bins_lookup >> strip_tac >>
  simp[Once panSemTheory.evaluate_def, lookup_code_def, shape_of_def, OPT_MMAP_def, FUPDATE_LIST_THM] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («x», ValWord (n2w x)) |+ («y», ValWord (n2w y)) |+ («z», ValWord (n2w z))`]
    mp_tac (Q.GEN `s` corr) >>
  impl_tac >- simp[] >> disch_then SUBST1_TAC >>
  simp[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; clock := t.clock - 1|> = t with clock := t.clock - 1` by simp[panSemTheory.state_component_equality] >>
  simp[]);
val call_mn3 = mmcall "MIN x (MIN y z)" mn3_correct "mn3";
val call_mx3 = mmcall "MAX x (MAX y z)" mx3_correct "mx3";
val sub8b = prove(``8 <= a /\ a < 18446744073709551616 ==> (n2w (a + 18446744073709551608) : word64) = n2w (a - 8)``,
  strip_tac >> `a + 18446744073709551608 = (a - 8) + 18446744073709551616` by decide_tac >>
  pop_assum SUBST1_TAC >> rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  `(n2w 18446744073709551616 : word64) = 0w` by EVAL_TAC >> asm_rewrite_tac [wordsTheory.WORD_ADD_0]);
val min_lt = prove(``x < 32768 ==> MIN x (MIN y z) < 18446744073709551616``, rw[MIN_DEF]);
val max_lt = prove(``x < 32768 /\ y < 32768 /\ z < 32768 ==> MAX x (MAX y z) < 18446744073709551616``, rw[MAX_DEF]);
val tch_correct = prove(``s.locals = FEMPTY |+ («a», ValWord a) |+ («op», ValWord (w2w (HD (enc c)))) |+ («lx», ValWord (n2w lx)) |+
     («hx», ValWord (n2w hx)) |+ («ly», ValWord (n2w ly)) |+ («hy», ValWord (n2w hy)) /\ cmd_ok c /\ bins_in s.code /\ 4 < s.clock /\
   (!j. j < LENGTH (enc c) ==> a + n2w (8 * j) IN s.memaddrs /\ s.memory (a + n2w (8 * j)) = Word (w2w (EL j (enc c)))) /\
   1 <= hx /\ 1 <= hy /\ hx < 4294967296 /\ hy < 4294967296 /\ lx < 4294967296 /\ ly < 4294967296 ==>
   ?ck. s.clock - 4 <= ck /\ evaluate (tch_body, s) = (SOME (Return (ValWord (if ptouch lx hx ly hy c then 1w else 0w))), s with <|locals := FEMPTY; clock := ck|>)``,
  strip_tac >> Cases_on `c` >> fs[enc_def, cmd_ok_def, image_ok_def, glyph_ok_def, max_side_def, max_rows_def] >>
  map_every (fn j => TRY (qpat_assum `!j. j < _ ==> _` (qspec_then [QUOTE (Int.toString j)] (assume_tac o SIMP_RULE (srw_ss()) [])))) (List.tabulate (15, I)) >>
  `!x. x < 32768 ==> (w2w (n2w x : word32) : word64) = n2w x` by simp[w2w_small] >>
  `!x. x <= 2048 ==> (w2w (n2w x : word32) : word64) = n2w x` by simp[w2w_small] >>
  fs[] >>
  `16 * hx < 2 ** 64 /\ 16 * hy < 2 ** 64 /\ 16 * lx + 8 < 2 ** 64 /\ 16 * ly + 8 < 2 ** 64 /\ 8 <= 16 * hx /\ 8 <= 16 * hy` by fs[] >>
  simp[tch_body_def] >>
  rpt (CHANGED_TAC (fs (pss @ w2w_lemmas @ [shl4, sub8, wordsTheory.word_add_n2w, lo64, ls64, min_lt, max_lt, sub8b, panSemTheory.dec_clock_def])) ORELSE IF_CASES_TAC ORELSE
       call_tac2 [call_mn3, call_mx3] (pss @ [panSemTheory.dec_clock_def])) >>
  rw[] >> fs[ptouch_def, panSemTheory.state_component_equality] >> TRY decide_tac >>
  fs[MIN_DEF, MAX_DEF] >> rw[] >> fs[] >> decide_tac);

Theorem touches_ptouch = touches_ptouch;
Theorem mn3_correct = mn3_correct;
Theorem mx3_correct = mx3_correct;
Theorem tch_correct = tch_correct;
Theorem bins_lookup = bins_lookup;
