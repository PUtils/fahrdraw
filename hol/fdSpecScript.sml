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
      else NONE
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

Definition cstep_def:
  cstep px py (p, mode) (Clear c) = (c, mode) /\
  cstep px py (p, mode) (Blend m) = (p, m) /\
  cstep px py (p, mode) (Rect x0 y0 x1 y1 c) =
    (if x0 <= px /\ px < x1 /\ y0 <= py /\ py < y1 then paint mode c p else p, mode) /\
  cstep px py (p, mode) (Tri x0 y0 x1 y1 x2 y2 c) =
    (if covers (int_of_num x0) (int_of_num y0) (int_of_num x1) (int_of_num y1) (int_of_num x2) (int_of_num y2) px py
       then paint mode c p else p, mode)
End

Definition pixel_def:
  pixel cs px py p = FST (FOLDL (cstep px py) (p, 0n) cs)
End

(* The image a command buffer draws over img: row by row, width w. *)
Definition draw_def:
  draw w h cs (img : word32 list) = GENLIST (\t. pixel cs (t MOD w) (t DIV w) (EL t img)) (w * h)
End
