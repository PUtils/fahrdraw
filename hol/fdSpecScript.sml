(* fahrdraw's specification: the command format decoded, and the image a list of commands draws, pixel by pixel. It says what
   tools/fdtools/reference.py runs, in integers: fixed-point vertices, edge functions with the top-left rule at pixel centres, and
   source-over on premultiplied colour rounded to nearest. *)
Theory fdSpec
Ancestors
  integer words list rich_list logroot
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
      | Paint num num num num num num num num num
          (* kind off n a b c d toff tn: the paint for the rectangles, triangles and glyphs after it. Kind 0 solid; 1 linear from
             (a, b) to (c, d); 2 radial about (a, b) of radius c; 3 conic about (a, b) from the angle c, its angles from the table of
             tn + 1 words at toff in the sources. The n stops are two words each at off in the sources. *)
      | Clip num num num num                      (* x0 y0 x1 y1: the clip after it, the pixels x0 <= x < x1, y0 <= y < y1 *)
      | Cover num num num num num num num         (* rule x0 y0 x1 y1 x2 y2: a triangle added to the shape, rule 0 union, 1 even-odd *)
      | Shape word32                              (* the shape painted by the share of each pixel's samples it covers, then emptied *)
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

Definition turn_def:
  turn = 65536n
End

(* A paint command's fields, but for where its stops and table are: solid with every other field 0; or 1 to 256 stops, points in
   the fixed-point range, a linear gradient's two points apart, a radial one's radius above 0, a conic one's start below a turn and
   its table 64 or 256 steps; the fields a kind does not use 0. *)
Definition paint_ok_def:
  paint_ok kind off n a b c d toff tn <=>
    if kind = 0n then off = 0n /\ n = 0n /\ a = 0n /\ b = 0n /\ c = 0n /\ d = 0n /\ toff = 0n /\ tn = 0n
    else kind <= 3 /\ 0 < n /\ n <= 256 /\ a < max_fixed /\ b < max_fixed /\
      (if kind = 1 then c < max_fixed /\ d < max_fixed /\ (a <> c \/ b <> d) /\ toff = 0 /\ tn = 0
       else if kind = 2 then 0 < c /\ c < max_fixed /\ d = 0 /\ toff = 0 /\ tn = 0
       else c < turn /\ d = 0 /\ (tn = 64 \/ tn = 256))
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
      else if op = 7w then
        (case ws of
           k :: off :: m :: a :: b :: c :: d :: toff :: tn :: ws =>
             if paint_ok (w2n k) (w2n off) (w2n m) (w2n a) (w2n b) (w2n c) (w2n d) (w2n toff) (w2n tn) then
               OPTION_MAP (CONS (Paint (w2n k) (w2n off) (w2n m) (w2n a) (w2n b) (w2n c) (w2n d) (w2n toff) (w2n tn))) (dcmds n ws)
             else NONE
         | _ => NONE)
      else if op = 8w then
        (case ws of
           x0 :: y0 :: x1 :: y1 :: ws =>
             if w2n x0 <= max_side /\ w2n y0 <= max_side /\ w2n x1 <= max_side /\ w2n y1 <= max_side then
               OPTION_MAP (CONS (Clip (w2n x0) (w2n y0) (w2n x1) (w2n y1))) (dcmds n ws)
             else NONE
         | _ => NONE)
      else if op = 9w then
        (case ws of
           m :: x0 :: y0 :: x1 :: y1 :: x2 :: y2 :: ws =>
             if w2n m <= 1 /\ EVERY (\v. w2n v < max_fixed) [x0; y0; x1; y1; x2; y2] then
               OPTION_MAP (CONS (Cover (w2n m) (w2n x0) (w2n y0) (w2n x1) (w2n y1) (w2n x2) (w2n y2))) (dcmds n ws)
             else NONE
         | _ => NONE)
      else if op = 10w then
        (case ws of c :: ws => if premul c then OPTION_MAP (CONS (Shape c)) (dcmds n ws) else NONE | _ => NONE)
      else NONE
End

(* Whether a list of commands reads only inside a sources buffer of ilen words: the checker is given that length, since the kernel
   cannot know it, and refuses an image that reaches past it. *)
Definition srcs_ok_def:
  srcs_ok ilen cs <=>
    EVERY (\c. case c of
                 Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa => off + (ih - 1) * st + iw <= ilen
               | Glyph off st gx gy gw gh dx dy col => off + (gy + gh - 1) * st + (gx + gw - 1) DIV 4 < ilen
               | Paint k off n a b c d toff tn => k = 0 \/ (off + 2 * n <= ilen /\ (k = 3 ==> toff + tn + 1 <= ilen))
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

(* Whether a triangle covers a point, in 1/16 pixel: wound so its area is positive, the point is inside all three edges. *)
Definition covers_at_def:
  covers_at (x0 : int) y0 x1 y1 x2 y2 cx cy <=>
    let a = edge x0 y0 x1 y1 x2 y2 in
      a <> 0 /\
      if 0 < a then inside x0 y0 x1 y1 cx cy /\ inside x1 y1 x2 y2 cx cy /\ inside x2 y2 x0 y0 cx cy
      else inside x0 y0 x2 y2 cx cy /\ inside x2 y2 x1 y1 cx cy /\ inside x1 y1 x0 y0 cx cy
End

(* Whether it covers the centre of pixel (px, py). *)
Definition covers_def:
  covers x0 y0 x1 y1 x2 y2 (px : num) (py : num) <=>
    covers_at x0 y0 x1 y1 x2 y2 (int_of_num (16 * px + 8)) (int_of_num (16 * py + 8))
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

(* ---- A shape ---- *)

(* The 16 points of a pixel a shape is sampled at, in 1/16 pixel from its corner: one in every column and every row of its grid. *)
Definition samples_def:
  samples = [(9n, 9n); (7, 5); (5, 10); (12, 7); (3, 6); (10, 13); (13, 11); (11, 3); (6, 14); (8, 1); (4, 2); (2, 12); (0, 8);
             (15, 4); (14, 15); (1, 0)]
End

(* Whether a triangle covers sample i of pixel (px, py). A shape is the samples covered, a function of i. *)
Definition scovers_def:
  scovers x0 y0 x1 y1 x2 y2 (px : num) (py : num) i <=>
    i < 16 /\ covers_at (int_of_num x0) (int_of_num y0) (int_of_num x1) (int_of_num y1) (int_of_num x2) (int_of_num y2)
               (int_of_num (16 * px + FST (EL i samples))) (int_of_num (16 * py + SND (EL i samples)))
End

(* How many of its samples a shape covers. *)
Definition scount_def:
  scount sh = SUM (GENLIST (\i. if sh i then 1n else 0) 16)
End

(* A colour with every channel scaled by n of 16 samples, rounded to nearest; premultiplied when the colour is. *)
Definition share_def:
  share c n =
    let sc = \i. (chan c i * n + 8) DIV 16 in
      (n2w (sc 0 + 256 * sc 1 + 65536 * sc 2 + 16777216 * sc 3) : word32)
End

(* ---- A gradient ---- *)

(* A colour with each channel above alpha read as alpha, so that any word is a premultiplied colour. *)
Definition clamp_def:
  clamp c = (n2w (MIN (chan c 0) (chan c 3) + 256 * MIN (chan c 1) (chan c 3) + 65536 * MIN (chan c 2) (chan c 3) +
                  16777216 * chan c 3) : word32)
End

(* Two colours mixed, the second weighted w / 256, each channel rounded to nearest. *)
Definition lerp_def:
  lerp c0 c1 w =
    let m = \i. (chan c0 i * (256 - w) + chan c1 i * w + 128) DIV 256 in
      (n2w (m 0 + 256 * m 1 + 65536 * m 2 + 16777216 * m 3) : word32)
End

(* The colour at t (0..turn) of the n stops at off in the sources, two words each: a position, read as at most a turn, and a colour,
   read premultiplied. Before the first stop its colour, past the last the last's, between two the two mixed in 256ths: read in
   order, each pair of stops past t leaving the colour as it is, so stops in order give the usual gradient and any words some colour. *)
Definition spos_def:
  spos (src : word32 list) off k = MIN (w2n (EL (off + 2 * k) src)) turn
End

Definition sstep_def:
  sstep src off t c k =
    let a = spos src off k in
    let b = spos src off (k + 1) in
      if b <= t then clamp (EL (off + 2 * k + 3) src)
      else if a <= t then lerp (clamp (EL (off + 2 * k + 1) src)) (clamp (EL (off + 2 * k + 3) src)) (((t - a) * 256) DIV (b - a))
      else c
End

Definition stops_def:
  stops src off n t = FOLDL (sstep src off t) (clamp (EL (off + 1) src)) (COUNT_LIST (n - 1))
End

(* Where pixel (px, py)'s centre falls on a gradient, 0..turn: on a linear one its projection on the line, exactly; on a radial one
   its distance from the centre, the integer square root in 1/16 pixel, over the radius; on a conic one its angle from the start,
   clockwise, from the quadrant's pseudo-angle |dy| / (|dx| + |dy|) looked up in the table and mixed in 256ths between entries. *)
Definition grad_t_def:
  grad_t (src : word32 list) kind (a : num) (b : num) (c : num) (d : num) toff tn px py =
    let ex = int_of_num (16 * px + 8) - &a in
    let ey = int_of_num (16 * py + 8) - &b in
    if kind = 1n then
      let fx = &c - &a in
      let fy = &d - &b in
      let num = ex * fx + ey * fy in
      let den = fx * fx + fy * fy in
        if num <= 0 then 0n else if den <= num then turn else Num ((num * &turn) / den)
    else if kind = 2 then
      let r = ROOT 2 (Num (ex * ex + ey * ey)) in
        if c <= r then turn else (r * turn) DIV c
    else
      let ax = Num (ABS ex) in
      let ay = Num (ABS ey) in
      let u = (if ax + ay = 0 then 0 else (ay * turn) DIV (ax + ay)) in
      let j = (u * tn) DIV turn in
      let f = ((u * tn) DIV 256) MOD 256 in
      let tab = \i. int_of_num (w2n (EL (toff + i) src) MOD turn) in
      let qa = (if j = tn then tab j else tab j + ((tab (j + 1) - tab j) * &f) / 256) in
      let th = (if 0 <= ey then (if 0 <= ex then qa else 32768 - qa) else if ex < 0 then 32768 + qa else 65536 - qa) in
        Num ((th - &c) % &turn)
End

(* A gradient's colour at pixel (px, py). *)
Definition gcol_def:
  gcol src kind off n a b c d toff tn px py = stops src off n (grad_t src kind a b c d toff tn px py)
End

(* The colour a rectangle, triangle or glyph of colour col is filled with under the paint g (a paint command's nine fields). *)
Definition fill_def:
  fill src g px py col =
    if HD g = 0n then col
    else gcol src (EL 0 g) (EL 1 g) (EL 2 g) (EL 3 g) (EL 4 g) (EL 5 g) (EL 6 g) (EL 7 g) (EL 8 g) px py
End

(* The pixel, the blend mode, the paint, whether the pixel is in the clip, and the shape, after one command: a draw changes the pixel
   only in the clip, and a clip replaces the one before it. A triangle joins the shape wherever the clip is. *)
Definition cstep_def:
  cstep src px py (p, mode, g, cl, sh) (Clear c) = ((if cl then c else p), mode, g, cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Blend m) = (p, m, g, cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Paint k off n a b c d toff tn) = (p, mode, [k; off; n; a; b; c; d; toff; tn], cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Clip x0 y0 x1 y1) = (p, mode, g, (x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1), sh) /\
  cstep src px py (p, mode, g, cl, sh) (Rect x0 y0 x1 y1 c) =
    ((if cl /\ x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1 then paint mode (fill src g px py c) p else p), mode, g, cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Tri x0 y0 x1 y1 x2 y2 c) =
    ((if cl /\ covers (int_of_num x0) (int_of_num y0) (int_of_num x1) (int_of_num y1) (int_of_num x2) (int_of_num y2) px py
        then paint mode (fill src g px py c) p else p), mode, g, cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Image off iw ih st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa) =
    ((if cl /\ dx0 <= px /\ px < dx1 /\ dy0 <= py /\ py < dy1 then
        paint mode (sample src off st dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 f opa px py) p else p), mode, g, cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Glyph off st gx gy gw gh dx dy c) =
    ((if cl /\ dx <= px /\ px < dx + gw /\ dy <= py /\ py < dy + gh then
        paint mode (tint (fill src g px py c) (coverage src off st (gx + px - dx) (gy + py - dy))) p else p), mode, g, cl, sh) /\
  cstep src px py (p, mode, g, cl, sh) (Cover rule x0 y0 x1 y1 x2 y2) =
    (p, mode, g, cl, (\i. if rule = 0n then sh i \/ scovers x0 y0 x1 y1 x2 y2 px py i else sh i <> scovers x0 y0 x1 y1 x2 y2 px py i)) /\
  cstep src px py (p, mode, g, cl, sh) (Shape c) =
    ((if cl /\ 0 < scount sh then paint mode (share (fill src g px py c) (scount sh)) p else p), mode, g, cl, (\i. F))
End

(* The pixel (px, py) becomes, from p, under commands cs reading images, atlases and stops from the sources src: replacing, solid,
   the whole image the clip, the shape empty. *)
Definition pixel_def:
  pixel src cs px py p = FST (FOLDL (cstep src px py) (p, 0n, REPLICATE 9 0n, T, (\i. F)) cs)
End

(* The image a command buffer draws over img, its images read from the sources src: row by row, width w. *)
Definition draw_def:
  draw src w h cs (img : word32 list) = GENLIST (\t. pixel src cs (t MOD w) (t DIV w) (EL t img)) (w * h)
End
