(* fahrdraw's specification: the command format decoded, and the image a list of commands draws, pixel by pixel. It says what
   tools/fdtools/reference.py runs, in integers: fixed-point vertices, edge functions with the top-left rule at pixel centres, and
   source-over on premultiplied colour rounded to nearest. *)
Theory fdSpec
Ancestors
  integer words list rich_list
Libs
  wordsLib intLib

Datatype:
  cmd = Clear word32
      | Rect num num num num word32               (* x0 y0 x1 y1: x0 <= x < x1, y0 <= y < y1 *)
      | Tri num num num num num num word32        (* vertices, in 1/16 pixel *)
      | Blend num                                 (* 0 replace, 1 source-over *)
      | Image num num num num num num num num num num num num num num
          (* off iw ih stride dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 filter opacity: the iw x ih pixels at off in the sources, row y at
             off + y * stride; its source rect sx0 <= x < sx1, sy0 <= y < sy1 drawn over dx0 <= x < dx1, dy0 <= y < dy1 *)
      | Glyph num num num num num num num num word32
          (* off stride gx gy gw gh dx dy colour: the gw x gh coverage rect at gx, gy of the atlas at off in the sources, four
             8-bit coverages a word, drawn 1:1 over dx <= x < dx + gw, dy <= y < dy + gh *)
End

(* ---- The format ---- *)

Definition magic_def:
  magic = 0x57524446n
End

Definition max_side_def:
  max_side = 2048n
End

Definition max_fixed_def:
  max_fixed = 32768n
End


Definition chan_def:
  chan (c : word32) i = (w2n c DIV 2 ** (8 * i)) MOD 256
End

Definition premul_def:
  premul c <=> chan c 0 <= chan c 3 /\ chan c 1 <= chan c 3 /\ chan c 2 <= chan c 3
End

(* An image command's fields, but for where its image is: a nonempty image of at most max_side a side, rows at least as long as it
   and at most max_side apart, a destination rect inside the largest image, a nonempty source rect inside the image, a filter (0
   nearest, 1 bilinear) and an opacity. *)
Definition image_ok_def:
  image_ok iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 (f : num) (opa : num) <=>
    0 < iw /\ iw <= max_side /\ 0 < ih /\ ih <= max_side /\ iw <= st /\ st <= max_side /\
    dx0 <= max_side /\ dy0 <= max_side /\ dx1 <= max_side /\ dy1 <= max_side /\
    sx0 < sx1 /\ sx1 <= iw /\ sy0 < sy1 /\ sy1 <= ih /\ f <= 1 /\ opa <= 255
End

Definition max_rows_def:
  max_rows = 65536n
End

(* A glyph command's fields, but for where its atlas is and its colour: rows of 1 to max_side words, a nonempty rect of at most
   max_side a side inside a row and the atlas's first max_rows rows, placed inside the largest image. *)
Definition glyph_ok_def:
  glyph_ok st gx gy gw gh dx dy <=>
    0 < st /\ st <= max_side /\ 0 < gw /\ gw <= max_side /\ 0 < gh /\ gh <= max_side /\ gx + gw <= 4 * st /\
    gy + gh <= max_rows /\ dx <= max_side /\ (dy : num) <= max_side
End

(* The commands of a buffer's words after its header, count of them, or NONE if they are not exactly count well-formed commands. *)
Definition dcmds_def:
  dcmds 0 ws = (if ws = [] then SOME [] else NONE) /\
  dcmds (SUC n) ws =
    case ws of
      [] => NONE
    | op :: ws =>
      if op = 1w then
        (case ws of c :: ws => if premul c then OPTION_MAP (CONS (Clear c)) (dcmds n ws) else NONE | _ => NONE)
      else if op = 2w then
        (case ws of
           x0 :: y0 :: x1 :: y1 :: c :: ws =>
             if premul c /\ w2n x0 <= max_side /\ w2n y0 <= max_side /\ w2n x1 <= max_side /\ w2n y1 <= max_side then
               OPTION_MAP (CONS (Rect (w2n x0) (w2n y0) (w2n x1) (w2n y1) c)) (dcmds n ws)
             else NONE
         | _ => NONE)
      else if op = 3w then
        (case ws of
           x0 :: y0 :: x1 :: y1 :: x2 :: y2 :: c :: ws =>
             if premul c /\ EVERY (\v. w2n v < max_fixed) [x0; y0; x1; y1; x2; y2] then
               OPTION_MAP (CONS (Tri (w2n x0) (w2n y0) (w2n x1) (w2n y1) (w2n x2) (w2n y2) c)) (dcmds n ws)
             else NONE
         | _ => NONE)
      else if op = 4w then
        (case ws of m :: ws => if w2n m <= 1 then OPTION_MAP (CONS (Blend (w2n m))) (dcmds n ws) else NONE | _ => NONE)
      else if op = 5w then
        (case ws of
           off :: iw :: ih :: st :: dx0 :: dy0 :: dx1 :: dy1 :: sx0 :: sy0 :: sx1 ::sy1 :: f :: opa :: ws =>
             if image_ok (w2n iw) (w2n ih) (w2n st) (w2n dx0) (w2n dy0) (w2n dx1) (w2n dy1) (w2n sx0) (w2n sy0) (w2n sx1) (w2n sy1)
                  (w2n f) (w2n opa) then
               OPTION_MAP (CONS (Image (w2n off) (w2n iw) (w2n ih) (w2n st) (w2n dx0) (w2n dy0) (w2n dx1) (w2n dy1)
                                  (w2n sx0) (w2n sy0) (w2n sx1) (w2n sy1) (w2n f) (w2n opa))) (dcmds n ws)
             else NONE
         | _ => NONE)
      else if op = 6w then
        (case ws of
           off :: st :: gx :: gy :: gw :: gh :: dx :: dy :: c :: ws =>
             if premul c /\ glyph_ok (w2n st) (w2n gx) (w2n gy) (w2n gw) (w2n gh) (w2n dx) (w2n dy) then
               OPTION_MAP (CONS (Glyph (w2n off) (w2n st) (w2n gx) (w2n gy) (w2n gw) (w2n gh) (w2n dx) (w2n dy) c)) (dcmds n ws)
             else NONE
         | _ => NONE)
      else NONE
End

(* Whether a list of commands reads only inside a sources buffer of ilen words: the checker is given that length, since the kernel
   cannot know it, and refuses an image that reaches past it. *)
Definition srcs_ok_def:
  srcs_ok ilen cs <=>
    EVERY (\c. case c of
                 Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa => off + (ih - 1) * st + iw <= ilen
               | Glyph off st gx gy gw gh dx dy col => off + (gy + gh - 1) * st + (gx + gw - 1) DIV 4 < ilen
               | _ => T) cs
End

(* A command buffer: its size and its commands, if the checker passes it. *)
Definition decode_def:
  decode ws =
    case ws of
      mg :: v :: n :: w :: h :: rest =>
        if w2n mg = magic /\ v = 1w /\ 0 < w2n w /\ w2n w <= max_side /\ 0 < w2n h /\ w2n h <= max_side then
          OPTION_MAP (\cs. (w2n w, w2n h, cs)) (dcmds (w2n n) rest)
        else NONE
    | _ => NONE
End

(* ---- What the commands draw ---- *)

(* Source-over on premultiplied colour: each channel s + (d * (255 - sa) + 127) DIV 255. *)
Definition over_def:
  over s d =
    let inv = 255 - chan s 3 in
    let oc = \i. chan s i + (chan d i * inv + 127) DIV 255 in
      (n2w (oc 0 + 256 * oc 1 + 65536 * oc 2 + 16777216 * oc 3) : word32)
End

Definition edge_def:
  edge (ax : int) ay bx by px py = (bx - ax) * (py - ay) - (by - ay) * (px - ax)
End

(* Of the two directions an edge can be walked in, exactly one is top-left; a point on the edge is inside only when walked that way. *)
Definition top_left_def:
  top_left (ax : int) ay bx by <=> by - ay < 0 \/ (by - ay = 0 /\ 0 < bx - ax)
End

Definition inside_def:
  inside (ax : int) ay bx by px py <=>
    0 < edge ax ay bx by px py \/ (edge ax ay bx by px py = 0 /\ top_left ax ay bx by)
End

(* Whether a triangle covers the centre of pixel (px, py): wound so its area is positive, the centre is inside all three edges. *)
Definition covers_def:
  covers (x0 : int) y0 x1 y1 x2 y2 (px : num) (py : num) <=>
    let cx = int_of_num (16 * px + 8) in
    let cy = int_of_num (16 * py + 8) in
    let a = edge x0 y0 x1 y1 x2 y2 in
      a <> 0 /\
      if 0 < a then inside x0 y0 x1 y1 cx cy /\ inside x1 y1 x2 y2 cx cy /\ inside x2 y2 x0 y0 cx cy
      else inside x0 y0 x2 y2 cx cy /\ inside x2 y2 x1 y1 cx cy /\ inside x1 y1 x0 y0 cx cy
End

(* The pixel and the blend mode after one command. *)
Definition paint_def:
  paint (mode : num) c p = if mode = 0 then c else over c p
End

(* ---- Sampling an image ---- *)

(* Where the centre of destination pixel p falls in the source, in 1/256 source pixels: the source rect s0 <= u < s1 stretched over
   the destination pixels d0 <= p < d1. *)
Definition coord_def:
  coord d0 d1 s0 s1 p = 256 * s0 + (256 * (2 * (p - d0) + 1) * (s1 - s0)) DIV (2 * (d1 - d0))
End

(* The two source pixels a bilinear sample at u mixes, and the second's weight in 256ths, clamped to the source rect: a pixel's
   centre is at 256 i + 128, so before the first centre the edge pixel is read alone (weight 0 on the second), and after the last
   the second tap is the first again. *)
Definition taps_def:
  taps u s0 s1 =
    let (i, f) = (if u < 256 * s0 + 128 then (s0, 0n) else ((u - 128) DIV 256, (u - 128) MOD 256)) in
      (i, (if i + 1 < s1 then i + 1 else i), f)
End

(* The four taps' channel i mixed by the weights fx, fy, rounded to nearest. *)
Definition mix_def:
  mix t00 t10 t01 t11 fx fy i =
    (chan t00 i * ((256 - fx) * (256 - fy)) + chan t10 i * (fx * (256 - fy)) + chan t01 i * ((256 - fx) * fy) +
     chan t11 i * (fx * fy) + 32768) DIV 65536
End

(* An image command's colour at destination pixel (px, py): its source sampled, nearest or bilinear, each channel scaled by the
   opacity and rounded to nearest, then each colour channel above alpha read as alpha, so that it is premultiplied whatever the
   source's words are. *)
Definition sample_def:
  sample (src : word32 list) off st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 (f : num) (opa : num) px py =
    let u = coord dx0 dx1 sx0 sx1 px in
    let v = coord dy0 dy1 sy0 sy1 py in
    let at = \x y. EL (off + y * st + x) src in
    let ch = (if f = 1 then
                (let (x0, x1, fx) = taps u sx0 sx1 in
                 let (y0, y1, fy) = taps v sy0 sy1 in
                   mix (at x0 y0) (at x1 y0) (at x0 y1) (at x1 y1) fx fy)
              else chan (at (u DIV 256) (v DIV 256))) in
    let sc = \i. (ch i * opa + 127) DIV 255 in
      (n2w (MIN (sc 0) (sc 3) + 256 * MIN (sc 1) (sc 3) + 65536 * MIN (sc 2) (sc 3) + 16777216 * sc 3) : word32)
End

(* ---- A glyph ---- *)

(* The atlas's coverage at (x, y): byte x MOD 4 of word off + y * st + x DIV 4. *)
Definition coverage_def:
  coverage (src : word32 list) off st x y = chan (EL (off + y * st + x DIV 4) src) (x MOD 4)
End

(* A colour with every channel scaled by a coverage, rounded to nearest; premultiplied when the colour is. *)
Definition tint_def:
  tint c cov =
    let sc = \i. (chan c i * cov + 127) DIV 255 in
      (n2w (sc 0 + 256 * sc 1 + 65536 * sc 2 + 16777216 * sc 3) : word32)
End

Definition cstep_def:
  cstep src px py (p, mode) (Clear c) = (c, mode) /\
  cstep src px py (p, mode) (Blend m) = (p, m) /\
  cstep src px py (p, mode) (Rect x0 y0 x1 y1 c) =
    (if x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1 then paint mode c p else p, mode) /\
  cstep src px py (p, mode) (Tri x0 y0 x1 y1 x2 y2 c) =
    (if covers (int_of_num x0) (int_of_num y0) (int_of_num x1) (int_of_num y1) (int_of_num x2) (int_of_num y2) px py
       then paint mode c p else p, mode) /\
  cstep src px py (p, mode) (Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa) =
    (if dx0 <= px /\ px < dx1 /\ dy0 <= py /\ py < dy1 then
       paint mode (sample src off st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa px py) p else p, mode) /\
  cstep src px py (p, mode) (Glyph off st gx gy gw gh dx dy c) =
    (if dx <= px /\ px < dx + gw /\ dy <= py /\ py < dy + gh then
       paint mode (tint c (coverage src off st (gx + px - dx) (gy + py - dy))) p else p, mode)
End

(* The pixel (px, py) becomes, from p, under commands cs reading images from the sources src. *)
Definition pixel_def:
  pixel src cs px py p = FST (FOLDL (cstep src px py) (p, 0n) cs)
End

(* The image a command buffer draws over img, its images read from the sources src: row by row, width w. *)
Definition draw_def:
  draw src w h cs (img : word32 list) = GENLIST (\t. pixel src cs (t MOD w) (t DIV w) (EL t img)) (w * h)
End
