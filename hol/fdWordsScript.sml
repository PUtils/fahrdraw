(* The kernels' words, as kernel/raster.fgk and kernel/tiled.fgk hold them, read from those files by `tools/fahrdraw kernel
   --hol-words`, and proved to be what nanoFahr's loader decodes to the kernels the proofs are about. nanoFahr's load_correct
   proves its loader (gpuload.pnk) builds exactly what dkernel decodes, so these words, loaded, are the kernels raster_correct and
   tiled_draws are about. *)
Theory fdWords
Ancestors
  fdKernel gpuLoad
Libs
  wordsLib

Definition raster_words_def:
  raster_words : word32 list = [
    0w; 6w; 1w; 19w; 2w; 6w; 2w; 20w; 1w; 0w; 3w; 6w; 2w; 21w; 1w; 0w;
    4w; 7w; 8w; 15w; 1w; 19w; 8w; 2w; 1w; 20w; 1w; 21w; 6w; 1w; 10w; 8w;
    5w; 1w; 19w; 1w; 20w; 6w; 1w; 11w; 8w; 3w; 1w; 19w; 1w; 20w; 6w; 1w;
    17w; 8w; 0w; 8w; 2w; 1w; 10w; 0w; 16w; 0w; 8w; 6w; 1w; 16w; 8w; 0w;
    8w; 2w; 1w; 11w; 0w; 16w; 0w; 8w; 6w; 2w; 3w; 2w; 1w; 19w; 6w; 1w;
    4w; 0w; 0w; 6w; 1w; 5w; 0w; 5w; 6w; 8w; 22w; 0w; 6w; 2w; 18w; 1w;
    1w; 5w; 7w; 8w; 13w; 1w; 18w; 0w; 1w; 6w; 2w; 0w; 1w; 8w; 0w; 1w;
    5w; 0w; 1w; 6w; 1w; 3w; 1w; 0w; 1w; 5w; 8w; 0w; 1w; 5w; 0w; 2w;
    7w; 8w; 13w; 1w; 18w; 0w; 2w; 6w; 2w; 6w; 1w; 8w; 0w; 1w; 5w; 0w;
    1w; 6w; 2w; 7w; 1w; 8w; 0w; 1w; 5w; 0w; 2w; 6w; 2w; 8w; 1w; 8w;
    0w; 1w; 5w; 0w; 3w; 6w; 2w; 9w; 1w; 8w; 0w; 1w; 5w; 0w; 4w; 6w;
    2w; 0w; 1w; 8w; 0w; 1w; 5w; 0w; 5w; 6w; 7w; 8w; 7w; 8w; 7w; 8w;
    17w; 1w; 6w; 1w; 10w; 8w; 15w; 1w; 10w; 1w; 8w; 8w; 7w; 8w; 17w; 1w;
    7w; 1w; 11w; 8w; 15w; 1w; 11w; 1w; 9w; 7w; 8w; 13w; 1w; 4w; 0w; 0w;
    1w; 3w; 1w; 0w; 6w; 1w; 1w; 8w; 1w; 0w; 255w; 8w; 11w; 1w; 0w; 0w;
    24w; 6w; 1w; 2w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w;
    0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 0w; 0w; 255w; 8w; 3w; 8w; 0w; 8w;
    2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 0w; 0w; 255w; 1w; 1w; 0w; 127w; 0w;
    255w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w;
    8w; 11w; 1w; 0w; 0w; 8w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w;
    8w; 11w; 1w; 3w; 0w; 8w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 8w;
    6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w;
    0w; 0w; 16w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w;
    3w; 0w; 16w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 16w; 6w; 1w; 2w;
    8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 24w;
    0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 24w;
    0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 24w; 1w; 3w; 1w; 2w; 0w; 1w;
    5w; 8w; 0w; 1w; 5w; 0w; 6w; 7w; 8w; 13w; 1w; 18w; 0w; 3w; 6w; 2w;
    6w; 1w; 8w; 0w; 1w; 5w; 0w; 1w; 6w; 2w; 7w; 1w; 8w; 0w; 1w; 5w;
    0w; 2w; 6w; 2w; 8w; 1w; 8w; 0w; 1w; 5w; 0w; 3w; 6w; 2w; 9w; 1w;
    8w; 0w; 1w; 5w; 0w; 4w; 6w; 2w; 13w; 1w; 8w; 0w; 1w; 5w; 0w; 5w;
    6w; 2w; 12w; 1w; 8w; 0w; 1w; 5w; 0w; 6w; 6w; 2w; 0w; 1w; 8w; 0w;
    1w; 5w; 0w; 7w; 6w; 1w; 14w; 8w; 1w; 8w; 2w; 8w; 1w; 1w; 8w; 1w;
    6w; 8w; 1w; 1w; 12w; 1w; 7w; 8w; 2w; 8w; 1w; 1w; 9w; 1w; 7w; 8w;
    1w; 1w; 13w; 1w; 6w; 6w; 7w; 8w; 14w; 1w; 14w; 0w; 0w; 6w; 7w; 8w;
    16w; 1w; 14w; 0w; 0w; 6w; 1w; 15w; 1w; 8w; 6w; 1w; 8w; 1w; 13w; 6w;
    1w; 13w; 1w; 15w; 6w; 1w; 15w; 1w; 9w; 6w; 1w; 9w; 1w; 12w; 1w; 12w;
    1w; 15w; 0w; 7w; 8w; 7w; 8w; 7w; 8w; 18w; 8w; 1w; 0w; 1w; 8w; 8w;
    8w; 16w; 8w; 1w; 1w; 9w; 1w; 7w; 0w; 0w; 8w; 7w; 8w; 13w; 8w; 1w;
    1w; 9w; 1w; 7w; 0w; 0w; 8w; 16w; 0w; 0w; 8w; 1w; 1w; 8w; 1w; 6w;
    8w; 1w; 8w; 2w; 8w; 1w; 1w; 8w; 1w; 6w; 8w; 1w; 1w; 16w; 1w; 7w;
    8w; 2w; 8w; 1w; 1w; 9w; 1w; 7w; 8w; 1w; 1w; 17w; 1w; 6w; 8w; 18w;
    8w; 1w; 0w; 1w; 8w; 8w; 8w; 16w; 8w; 1w; 1w; 12w; 1w; 9w; 0w; 0w;
    8w; 7w; 8w; 13w; 8w; 1w; 1w; 12w; 1w; 9w; 0w; 0w; 8w; 16w; 0w; 0w;
    8w; 1w; 1w; 13w; 1w; 8w; 8w; 1w; 8w; 2w; 8w; 1w; 1w; 13w; 1w; 8w;
    8w; 1w; 1w; 16w; 1w; 9w; 8w; 2w; 8w; 1w; 1w; 12w; 1w; 9w; 8w; 1w;
    1w; 17w; 1w; 8w; 8w; 18w; 8w; 1w; 0w; 1w; 8w; 8w; 8w; 16w; 8w; 1w;
    1w; 7w; 1w; 12w; 0w; 0w; 8w; 7w; 8w; 13w; 8w; 1w; 1w; 7w; 1w; 12w;
    0w; 0w; 8w; 16w; 0w; 0w; 8w; 1w; 1w; 6w; 1w; 13w; 8w; 1w; 8w; 2w;
    8w; 1w; 1w; 6w; 1w; 13w; 8w; 1w; 1w; 16w; 1w; 12w; 8w; 2w; 8w; 1w;
    1w; 7w; 1w; 12w; 8w; 1w; 1w; 17w; 1w; 13w; 7w; 8w; 13w; 1w; 4w; 0w;
    0w; 1w; 3w; 1w; 0w; 6w; 1w; 1w; 8w; 1w; 0w; 255w; 8w; 11w; 1w; 0w;
    0w; 24w; 6w; 1w; 2w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w;
    8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 0w; 0w; 255w; 8w; 3w; 8w; 0w;
    8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 0w; 0w; 255w; 1w; 1w; 0w; 127w;
    0w; 255w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w;
    7w; 8w; 11w; 1w; 0w; 0w; 8w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w;
    7w; 8w; 11w; 1w; 3w; 0w; 8w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w;
    8w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w;
    1w; 0w; 0w; 16w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w;
    1w; 3w; 0w; 16w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 16w; 6w; 1w;
    2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w;
    24w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w;
    24w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 24w; 1w; 3w; 1w; 2w; 0w;
    0w; 1w; 5w; 8w; 0w; 1w; 5w; 0w; 8w; 7w; 8w; 13w; 1w; 18w; 0w; 4w;
    6w; 2w; 4w; 1w; 8w; 0w; 1w; 5w; 0w; 1w; 1w; 5w; 8w; 0w; 1w; 5w;
    0w; 2w; 7w; 8w; 13w; 1w; 18w; 0w; 5w; 6w; 2w; 40w; 1w; 8w; 0w; 1w;
    5w; 0w; 1w; 6w; 2w; 41w; 1w; 8w; 0w; 1w; 5w; 0w; 4w; 6w; 2w; 6w;
    1w; 8w; 0w; 1w; 5w; 0w; 5w; 6w; 2w; 7w; 1w; 8w; 0w; 1w; 5w; 0w;
    6w; 6w; 2w; 8w; 1w; 8w; 0w; 1w; 5w; 0w; 7w; 6w; 2w; 9w; 1w; 8w;
    0w; 1w; 5w; 0w; 8w; 6w; 2w; 29w; 1w; 8w; 0w; 1w; 5w; 0w; 9w; 6w;
    2w; 35w; 1w; 8w; 0w; 1w; 5w; 0w; 10w; 6w; 2w; 32w; 1w; 8w; 0w; 1w;
    5w; 0w; 11w; 6w; 2w; 38w; 1w; 8w; 0w; 1w; 5w; 0w; 12w; 6w; 2w; 50w;
    1w; 8w; 0w; 1w; 5w; 0w; 13w; 6w; 2w; 51w; 1w; 8w; 0w; 1w; 5w; 0w;
    14w; 6w; 7w; 8w; 7w; 8w; 7w; 8w; 17w; 1w; 6w; 1w; 10w; 8w; 15w; 1w;
    10w; 1w; 8w; 8w; 7w; 8w; 17w; 1w; 7w; 1w; 11w; 8w; 15w; 1w; 11w; 1w;
    9w; 6w; 1w; 28w; 8w; 0w; 8w; 2w; 0w; 256w; 1w; 29w; 8w; 3w; 8w; 2w;
    8w; 2w; 0w; 256w; 8w; 0w; 8w; 2w; 0w; 2w; 8w; 1w; 1w; 10w; 1w; 6w;
    0w; 1w; 8w; 1w; 1w; 32w; 1w; 29w; 8w; 2w; 0w; 2w; 8w; 1w; 1w; 8w;
    1w; 6w; 6w; 1w; 34w; 8w; 0w; 8w; 2w; 0w; 256w; 1w; 35w; 8w; 3w; 8w;
    2w; 8w; 2w; 0w; 256w; 8w; 0w; 8w; 2w; 0w; 2w; 8w; 1w; 1w; 11w; 1w;
    7w; 0w; 1w; 8w; 1w; 1w; 38w; 1w; 35w; 8w; 2w; 0w; 2w; 8w; 1w; 1w;
    9w; 1w; 7w; 6w; 7w; 8w; 13w; 1w; 50w; 0w; 1w; 6w; 6w; 7w; 8w; 15w;
    1w; 28w; 8w; 0w; 8w; 2w; 0w; 256w; 1w; 29w; 0w; 128w; 6w; 1w; 30w; 1w;
    29w; 1w; 31w; 0w; 0w; 6w; 1w; 30w; 8w; 3w; 8w; 1w; 1w; 28w; 0w; 128w;
    0w; 256w; 1w; 31w; 8w; 5w; 8w; 1w; 1w; 28w; 0w; 128w; 0w; 256w; 7w; 8w;
    15w; 8w; 0w; 1w; 30w; 0w; 1w; 1w; 32w; 1w; 33w; 8w; 0w; 1w; 30w; 0w;
    1w; 1w; 33w; 1w; 30w; 6w; 6w; 7w; 8w; 15w; 1w; 34w; 8w; 0w; 8w; 2w;
    0w; 256w; 1w; 35w; 0w; 128w; 6w; 1w; 36w; 1w; 35w; 1w; 37w; 0w; 0w; 6w;
    1w; 36w; 8w; 3w; 8w; 1w; 1w; 34w; 0w; 128w; 0w; 256w; 1w; 37w; 8w; 5w;
    8w; 1w; 1w; 34w; 0w; 128w; 0w; 256w; 7w; 8w; 15w; 8w; 0w; 1w; 36w; 0w;
    1w; 1w; 38w; 1w; 39w; 8w; 0w; 1w; 36w; 0w; 1w; 1w; 39w; 1w; 36w; 6w;
    2w; 42w; 3w; 8w; 0w; 1w; 40w; 8w; 0w; 8w; 2w; 1w; 36w; 1w; 41w; 1w;
    30w; 6w; 2w; 43w; 3w; 8w; 0w; 1w; 40w; 8w; 0w; 8w; 2w; 1w; 36w; 1w;
    41w; 1w; 33w; 6w; 2w; 44w; 3w; 8w; 0w; 1w; 40w; 8w; 0w; 8w; 2w; 1w;
    39w; 1w; 41w; 1w; 30w; 6w; 2w; 45w; 3w; 8w; 0w; 1w; 40w; 8w; 0w; 8w;
    2w; 1w; 39w; 1w; 41w; 1w; 33w; 6w; 1w; 46w; 8w; 3w; 8w; 0w; 8w; 0w;
    8w; 0w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 0w; 0w; 255w;
    8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w;
    8w; 7w; 8w; 11w; 1w; 43w; 0w; 0w; 0w; 255w; 8w; 2w; 1w; 31w; 8w; 1w;
    0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 44w; 0w; 0w; 0w; 255w;
    8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w;
    1w; 45w; 0w; 0w; 0w; 255w; 8w; 2w; 1w; 31w; 1w; 37w; 0w; 32768w; 0w; 65536w;
    6w; 1w; 47w; 8w; 3w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 2w; 8w;
    7w; 8w; 11w; 1w; 42w; 0w; 8w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w;
    31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 43w; 0w;
    8w; 0w; 255w; 8w; 2w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w;
    7w; 8w; 11w; 1w; 44w; 0w; 8w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w;
    31w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 45w; 0w; 8w; 0w; 255w; 8w;
    2w; 1w; 31w; 1w; 37w; 0w; 32768w; 0w; 65536w; 6w; 1w; 48w; 8w; 3w; 8w; 0w;
    8w; 0w; 8w; 0w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 16w;
    0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w;
    8w; 2w; 8w; 7w; 8w; 11w; 1w; 43w; 0w; 16w; 0w; 255w; 8w; 2w; 1w; 31w;
    8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 44w; 0w; 16w;
    0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 1w; 37w; 8w; 2w; 8w; 7w;
    8w; 11w; 1w; 45w; 0w; 16w; 0w; 255w; 8w; 2w; 1w; 31w; 1w; 37w; 0w; 32768w;
    0w; 65536w; 1w; 49w; 8w; 3w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 2w;
    8w; 7w; 8w; 11w; 1w; 42w; 0w; 24w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w;
    1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 43w;
    0w; 24w; 0w; 255w; 8w; 2w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w;
    8w; 7w; 8w; 11w; 1w; 44w; 0w; 24w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w;
    1w; 31w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 45w; 0w; 24w; 0w; 255w;
    8w; 2w; 1w; 31w; 1w; 37w; 0w; 32768w; 0w; 65536w; 6w; 2w; 42w; 3w; 8w; 0w;
    1w; 40w; 8w; 0w; 8w; 2w; 8w; 3w; 1w; 34w; 0w; 256w; 1w; 41w; 8w; 3w;
    1w; 28w; 0w; 256w; 6w; 1w; 46w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 0w; 0w;
    255w; 6w; 1w; 47w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 8w; 0w; 255w; 6w; 1w;
    48w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 16w; 0w; 255w; 1w; 49w; 8w; 7w; 8w;
    11w; 1w; 42w; 0w; 24w; 0w; 255w; 6w; 1w; 46w; 8w; 3w; 8w; 0w; 8w; 2w;
    1w; 46w; 1w; 51w; 0w; 127w; 0w; 255w; 6w; 1w; 47w; 8w; 3w; 8w; 0w; 8w;
    2w; 1w; 47w; 1w; 51w; 0w; 127w; 0w; 255w; 6w; 1w; 48w; 8w; 3w; 8w; 0w;
    8w; 2w; 1w; 48w; 1w; 51w; 0w; 127w; 0w; 255w; 6w; 1w; 49w; 8w; 3w; 8w;
    0w; 8w; 2w; 1w; 49w; 1w; 51w; 0w; 127w; 0w; 255w; 6w; 7w; 8w; 15w; 1w;
    49w; 1w; 46w; 1w; 46w; 1w; 49w; 0w; 6w; 7w; 8w; 15w; 1w; 49w; 1w; 47w;
    1w; 47w; 1w; 49w; 0w; 6w; 7w; 8w; 15w; 1w; 49w; 1w; 48w; 1w; 48w; 1w;
    49w; 0w; 6w; 1w; 0w; 8w; 8w; 8w; 8w; 1w; 46w; 8w; 10w; 1w; 47w; 0w;
    8w; 8w; 8w; 8w; 10w; 1w; 48w; 0w; 16w; 8w; 10w; 1w; 49w; 0w; 24w; 7w;
    8w; 13w; 1w; 4w; 0w; 0w; 1w; 3w; 1w; 0w; 6w; 1w; 1w; 8w; 1w; 0w;
    255w; 8w; 11w; 1w; 0w; 0w; 24w; 6w; 1w; 2w; 0w; 0w; 6w; 1w; 2w; 8w;
    8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 0w; 0w;
    255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 0w; 0w;
    255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w;
    8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 8w; 0w; 255w; 8w; 3w;
    8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 8w; 0w; 255w; 1w; 1w;
    0w; 127w; 0w; 255w; 0w; 8w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w;
    0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 16w; 0w; 255w; 8w; 3w; 8w; 0w; 8w;
    2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 16w; 0w; 255w; 1w; 1w; 0w; 127w; 0w;
    255w; 0w; 16w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w;
    8w; 11w; 1w; 0w; 0w; 24w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w;
    8w; 11w; 1w; 3w; 0w; 24w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 24w;
    1w; 3w; 1w; 2w; 0w; 1w; 5w; 8w; 0w; 1w; 5w; 0w; 15w; 0w; 3w; 2w;
    1w; 19w; 1w; 3w; 0w
  ]
End

Theorem raster_words_load:
  dkernel raster_words = SOME raster_kernel
Proof
  EVAL_TAC
QED

Definition tiled_words_def:
  tiled_words : word32 list = [
    0w; 6w; 1w; 19w; 2w; 6w; 2w; 20w; 1w; 0w; 3w; 6w; 2w; 21w; 1w; 0w;
    4w; 7w; 8w; 15w; 1w; 19w; 8w; 2w; 1w; 20w; 1w; 21w; 6w; 1w; 10w; 8w;
    5w; 1w; 19w; 1w; 20w; 6w; 1w; 11w; 8w; 3w; 1w; 19w; 1w; 20w; 6w; 1w;
    17w; 8w; 0w; 8w; 2w; 1w; 10w; 0w; 16w; 0w; 8w; 6w; 1w; 16w; 8w; 0w;
    8w; 2w; 1w; 11w; 0w; 16w; 0w; 8w; 6w; 2w; 3w; 2w; 1w; 19w; 6w; 1w;
    4w; 0w; 0w; 6w; 2w; 23w; 4w; 0w; 0w; 6w; 2w; 24w; 4w; 0w; 1w; 6w;
    1w; 25w; 8w; 0w; 8w; 2w; 8w; 3w; 1w; 11w; 1w; 23w; 1w; 24w; 8w; 3w;
    1w; 10w; 1w; 23w; 6w; 2w; 26w; 4w; 8w; 0w; 1w; 25w; 0w; 4w; 6w; 2w;
    27w; 4w; 8w; 0w; 1w; 25w; 0w; 5w; 6w; 8w; 22w; 0w; 7w; 8w; 15w; 8w;
    0w; 1w; 26w; 1w; 22w; 1w; 27w; 6w; 2w; 5w; 4w; 8w; 0w; 1w; 26w; 1w;
    22w; 6w; 2w; 18w; 1w; 1w; 5w; 7w; 8w; 13w; 1w; 18w; 0w; 1w; 6w; 2w;
    0w; 1w; 8w; 0w; 1w; 5w; 0w; 1w; 6w; 1w; 3w; 1w; 0w; 1w; 5w; 8w;
    0w; 1w; 5w; 0w; 2w; 7w; 8w; 13w; 1w; 18w; 0w; 2w; 6w; 2w; 6w; 1w;
    8w; 0w; 1w; 5w; 0w; 1w; 6w; 2w; 7w; 1w; 8w; 0w; 1w; 5w; 0w; 2w;
    6w; 2w; 8w; 1w; 8w; 0w; 1w; 5w; 0w; 3w; 6w; 2w; 9w; 1w; 8w; 0w;
    1w; 5w; 0w; 4w; 6w; 2w; 0w; 1w; 8w; 0w; 1w; 5w; 0w; 5w; 6w; 7w;
    8w; 7w; 8w; 7w; 8w; 17w; 1w; 6w; 1w; 10w; 8w; 15w; 1w; 10w; 1w; 8w;
    8w; 7w; 8w; 17w; 1w; 7w; 1w; 11w; 8w; 15w; 1w; 11w; 1w; 9w; 7w; 8w;
    13w; 1w; 4w; 0w; 0w; 1w; 3w; 1w; 0w; 6w; 1w; 1w; 8w; 1w; 0w; 255w;
    8w; 11w; 1w; 0w; 0w; 24w; 6w; 1w; 2w; 0w; 0w; 6w; 1w; 2w; 8w; 8w;
    1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 0w; 0w; 255w;
    8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 0w; 0w; 255w;
    1w; 1w; 0w; 127w; 0w; 255w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w;
    10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 8w; 0w; 255w; 8w; 3w; 8w;
    0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 8w; 0w; 255w; 1w; 1w; 0w;
    127w; 0w; 255w; 0w; 8w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w;
    8w; 7w; 8w; 11w; 1w; 0w; 0w; 16w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w;
    8w; 7w; 8w; 11w; 1w; 3w; 0w; 16w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w;
    0w; 16w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w;
    11w; 1w; 0w; 0w; 24w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w;
    11w; 1w; 3w; 0w; 24w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 24w; 1w;
    3w; 1w; 2w; 0w; 1w; 5w; 8w; 0w; 1w; 5w; 0w; 6w; 7w; 8w; 13w; 1w;
    18w; 0w; 3w; 6w; 2w; 6w; 1w; 8w; 0w; 1w; 5w; 0w; 1w; 6w; 2w; 7w;
    1w; 8w; 0w; 1w; 5w; 0w; 2w; 6w; 2w; 8w; 1w; 8w; 0w; 1w; 5w; 0w;
    3w; 6w; 2w; 9w; 1w; 8w; 0w; 1w; 5w; 0w; 4w; 6w; 2w; 13w; 1w; 8w;
    0w; 1w; 5w; 0w; 5w; 6w; 2w; 12w; 1w; 8w; 0w; 1w; 5w; 0w; 6w; 6w;
    2w; 0w; 1w; 8w; 0w; 1w; 5w; 0w; 7w; 6w; 1w; 14w; 8w; 1w; 8w; 2w;
    8w; 1w; 1w; 8w; 1w; 6w; 8w; 1w; 1w; 12w; 1w; 7w; 8w; 2w; 8w; 1w;
    1w; 9w; 1w; 7w; 8w; 1w; 1w; 13w; 1w; 6w; 6w; 7w; 8w; 14w; 1w; 14w;
    0w; 0w; 6w; 7w; 8w; 16w; 1w; 14w; 0w; 0w; 6w; 1w; 15w; 1w; 8w; 6w;
    1w; 8w; 1w; 13w; 6w; 1w; 13w; 1w; 15w; 6w; 1w; 15w; 1w; 9w; 6w; 1w;
    9w; 1w; 12w; 1w; 12w; 1w; 15w; 0w; 7w; 8w; 7w; 8w; 7w; 8w; 18w; 8w;
    1w; 0w; 1w; 8w; 8w; 8w; 16w; 8w; 1w; 1w; 9w; 1w; 7w; 0w; 0w; 8w;
    7w; 8w; 13w; 8w; 1w; 1w; 9w; 1w; 7w; 0w; 0w; 8w; 16w; 0w; 0w; 8w;
    1w; 1w; 8w; 1w; 6w; 8w; 1w; 8w; 2w; 8w; 1w; 1w; 8w; 1w; 6w; 8w;
    1w; 1w; 16w; 1w; 7w; 8w; 2w; 8w; 1w; 1w; 9w; 1w; 7w; 8w; 1w; 1w;
    17w; 1w; 6w; 8w; 18w; 8w; 1w; 0w; 1w; 8w; 8w; 8w; 16w; 8w; 1w; 1w;
    12w; 1w; 9w; 0w; 0w; 8w; 7w; 8w; 13w; 8w; 1w; 1w; 12w; 1w; 9w; 0w;
    0w; 8w; 16w; 0w; 0w; 8w; 1w; 1w; 13w; 1w; 8w; 8w; 1w; 8w; 2w; 8w;
    1w; 1w; 13w; 1w; 8w; 8w; 1w; 1w; 16w; 1w; 9w; 8w; 2w; 8w; 1w; 1w;
    12w; 1w; 9w; 8w; 1w; 1w; 17w; 1w; 8w; 8w; 18w; 8w; 1w; 0w; 1w; 8w;
    8w; 8w; 16w; 8w; 1w; 1w; 7w; 1w; 12w; 0w; 0w; 8w; 7w; 8w; 13w; 8w;
    1w; 1w; 7w; 1w; 12w; 0w; 0w; 8w; 16w; 0w; 0w; 8w; 1w; 1w; 6w; 1w;
    13w; 8w; 1w; 8w; 2w; 8w; 1w; 1w; 6w; 1w; 13w; 8w; 1w; 1w; 16w; 1w;
    12w; 8w; 2w; 8w; 1w; 1w; 7w; 1w; 12w; 8w; 1w; 1w; 17w; 1w; 13w; 7w;
    8w; 13w; 1w; 4w; 0w; 0w; 1w; 3w; 1w; 0w; 6w; 1w; 1w; 8w; 1w; 0w;
    255w; 8w; 11w; 1w; 0w; 0w; 24w; 6w; 1w; 2w; 0w; 0w; 6w; 1w; 2w; 8w;
    8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 0w; 0w;
    255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 0w; 0w;
    255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w;
    8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 8w; 0w; 255w; 8w; 3w;
    8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 8w; 0w; 255w; 1w; 1w;
    0w; 127w; 0w; 255w; 0w; 8w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w;
    0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 16w; 0w; 255w; 8w; 3w; 8w; 0w; 8w;
    2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 16w; 0w; 255w; 1w; 1w; 0w; 127w; 0w;
    255w; 0w; 16w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w;
    8w; 11w; 1w; 0w; 0w; 24w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w;
    8w; 11w; 1w; 3w; 0w; 24w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 24w;
    1w; 3w; 1w; 2w; 0w; 0w; 1w; 5w; 8w; 0w; 1w; 5w; 0w; 8w; 7w; 8w;
    13w; 1w; 18w; 0w; 4w; 6w; 2w; 4w; 1w; 8w; 0w; 1w; 5w; 0w; 1w; 1w;
    5w; 8w; 0w; 1w; 5w; 0w; 2w; 7w; 8w; 13w; 1w; 18w; 0w; 5w; 6w; 2w;
    40w; 1w; 8w; 0w; 1w; 5w; 0w; 1w; 6w; 2w; 41w; 1w; 8w; 0w; 1w; 5w;
    0w; 4w; 6w; 2w; 6w; 1w; 8w; 0w; 1w; 5w; 0w; 5w; 6w; 2w; 7w; 1w;
    8w; 0w; 1w; 5w; 0w; 6w; 6w; 2w; 8w; 1w; 8w; 0w; 1w; 5w; 0w; 7w;
    6w; 2w; 9w; 1w; 8w; 0w; 1w; 5w; 0w; 8w; 6w; 2w; 29w; 1w; 8w; 0w;
    1w; 5w; 0w; 9w; 6w; 2w; 35w; 1w; 8w; 0w; 1w; 5w; 0w; 10w; 6w; 2w;
    32w; 1w; 8w; 0w; 1w; 5w; 0w; 11w; 6w; 2w; 38w; 1w; 8w; 0w; 1w; 5w;
    0w; 12w; 6w; 2w; 50w; 1w; 8w; 0w; 1w; 5w; 0w; 13w; 6w; 2w; 51w; 1w;
    8w; 0w; 1w; 5w; 0w; 14w; 6w; 7w; 8w; 7w; 8w; 7w; 8w; 17w; 1w; 6w;
    1w; 10w; 8w; 15w; 1w; 10w; 1w; 8w; 8w; 7w; 8w; 17w; 1w; 7w; 1w; 11w;
    8w; 15w; 1w; 11w; 1w; 9w; 6w; 1w; 28w; 8w; 0w; 8w; 2w; 0w; 256w; 1w;
    29w; 8w; 3w; 8w; 2w; 8w; 2w; 0w; 256w; 8w; 0w; 8w; 2w; 0w; 2w; 8w;
    1w; 1w; 10w; 1w; 6w; 0w; 1w; 8w; 1w; 1w; 32w; 1w; 29w; 8w; 2w; 0w;
    2w; 8w; 1w; 1w; 8w; 1w; 6w; 6w; 1w; 34w; 8w; 0w; 8w; 2w; 0w; 256w;
    1w; 35w; 8w; 3w; 8w; 2w; 8w; 2w; 0w; 256w; 8w; 0w; 8w; 2w; 0w; 2w;
    8w; 1w; 1w; 11w; 1w; 7w; 0w; 1w; 8w; 1w; 1w; 38w; 1w; 35w; 8w; 2w;
    0w; 2w; 8w; 1w; 1w; 9w; 1w; 7w; 6w; 7w; 8w; 13w; 1w; 50w; 0w; 1w;
    6w; 6w; 7w; 8w; 15w; 1w; 28w; 8w; 0w; 8w; 2w; 0w; 256w; 1w; 29w; 0w;
    128w; 6w; 1w; 30w; 1w; 29w; 1w; 31w; 0w; 0w; 6w; 1w; 30w; 8w; 3w; 8w;
    1w; 1w; 28w; 0w; 128w; 0w; 256w; 1w; 31w; 8w; 5w; 8w; 1w; 1w; 28w; 0w;
    128w; 0w; 256w; 7w; 8w; 15w; 8w; 0w; 1w; 30w; 0w; 1w; 1w; 32w; 1w; 33w;
    8w; 0w; 1w; 30w; 0w; 1w; 1w; 33w; 1w; 30w; 6w; 6w; 7w; 8w; 15w; 1w;
    34w; 8w; 0w; 8w; 2w; 0w; 256w; 1w; 35w; 0w; 128w; 6w; 1w; 36w; 1w; 35w;
    1w; 37w; 0w; 0w; 6w; 1w; 36w; 8w; 3w; 8w; 1w; 1w; 34w; 0w; 128w; 0w;
    256w; 1w; 37w; 8w; 5w; 8w; 1w; 1w; 34w; 0w; 128w; 0w; 256w; 7w; 8w; 15w;
    8w; 0w; 1w; 36w; 0w; 1w; 1w; 38w; 1w; 39w; 8w; 0w; 1w; 36w; 0w; 1w;
    1w; 39w; 1w; 36w; 6w; 2w; 42w; 3w; 8w; 0w; 1w; 40w; 8w; 0w; 8w; 2w;
    1w; 36w; 1w; 41w; 1w; 30w; 6w; 2w; 43w; 3w; 8w; 0w; 1w; 40w; 8w; 0w;
    8w; 2w; 1w; 36w; 1w; 41w; 1w; 33w; 6w; 2w; 44w; 3w; 8w; 0w; 1w; 40w;
    8w; 0w; 8w; 2w; 1w; 39w; 1w; 41w; 1w; 30w; 6w; 2w; 45w; 3w; 8w; 0w;
    1w; 40w; 8w; 0w; 8w; 2w; 1w; 39w; 1w; 41w; 1w; 33w; 6w; 1w; 46w; 8w;
    3w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w;
    42w; 0w; 0w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 8w; 1w; 0w;
    256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 43w; 0w; 0w; 0w; 255w; 8w;
    2w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w;
    44w; 0w; 0w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 1w; 37w; 8w;
    2w; 8w; 7w; 8w; 11w; 1w; 45w; 0w; 0w; 0w; 255w; 8w; 2w; 1w; 31w; 1w;
    37w; 0w; 32768w; 0w; 65536w; 6w; 1w; 47w; 8w; 3w; 8w; 0w; 8w; 0w; 8w; 0w;
    8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 8w; 0w; 255w; 8w; 2w;
    8w; 1w; 0w; 256w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w;
    8w; 11w; 1w; 43w; 0w; 8w; 0w; 255w; 8w; 2w; 1w; 31w; 8w; 1w; 0w; 256w;
    1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 44w; 0w; 8w; 0w; 255w; 8w; 2w;
    8w; 1w; 0w; 256w; 1w; 31w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 45w;
    0w; 8w; 0w; 255w; 8w; 2w; 1w; 31w; 1w; 37w; 0w; 32768w; 0w; 65536w; 6w; 1w;
    48w; 8w; 3w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 0w; 8w; 2w; 8w; 7w; 8w;
    11w; 1w; 42w; 0w; 16w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 8w;
    1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 43w; 0w; 16w; 0w;
    255w; 8w; 2w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w;
    11w; 1w; 44w; 0w; 16w; 0w; 255w; 8w; 2w; 8w; 1w; 0w; 256w; 1w; 31w; 1w;
    37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 45w; 0w; 16w; 0w; 255w; 8w; 2w; 1w;
    31w; 1w; 37w; 0w; 32768w; 0w; 65536w; 1w; 49w; 8w; 3w; 8w; 0w; 8w; 0w; 8w;
    0w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 24w; 0w; 255w; 8w;
    2w; 8w; 1w; 0w; 256w; 1w; 31w; 8w; 1w; 0w; 256w; 1w; 37w; 8w; 2w; 8w;
    7w; 8w; 11w; 1w; 43w; 0w; 24w; 0w; 255w; 8w; 2w; 1w; 31w; 8w; 1w; 0w;
    256w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 44w; 0w; 24w; 0w; 255w; 8w;
    2w; 8w; 1w; 0w; 256w; 1w; 31w; 1w; 37w; 8w; 2w; 8w; 7w; 8w; 11w; 1w;
    45w; 0w; 24w; 0w; 255w; 8w; 2w; 1w; 31w; 1w; 37w; 0w; 32768w; 0w; 65536w; 6w;
    2w; 42w; 3w; 8w; 0w; 1w; 40w; 8w; 0w; 8w; 2w; 8w; 3w; 1w; 34w; 0w;
    256w; 1w; 41w; 8w; 3w; 1w; 28w; 0w; 256w; 6w; 1w; 46w; 8w; 7w; 8w; 11w;
    1w; 42w; 0w; 0w; 0w; 255w; 6w; 1w; 47w; 8w; 7w; 8w; 11w; 1w; 42w; 0w;
    8w; 0w; 255w; 6w; 1w; 48w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 16w; 0w; 255w;
    1w; 49w; 8w; 7w; 8w; 11w; 1w; 42w; 0w; 24w; 0w; 255w; 6w; 1w; 46w; 8w;
    3w; 8w; 0w; 8w; 2w; 1w; 46w; 1w; 51w; 0w; 127w; 0w; 255w; 6w; 1w; 47w;
    8w; 3w; 8w; 0w; 8w; 2w; 1w; 47w; 1w; 51w; 0w; 127w; 0w; 255w; 6w; 1w;
    48w; 8w; 3w; 8w; 0w; 8w; 2w; 1w; 48w; 1w; 51w; 0w; 127w; 0w; 255w; 6w;
    1w; 49w; 8w; 3w; 8w; 0w; 8w; 2w; 1w; 49w; 1w; 51w; 0w; 127w; 0w; 255w;
    6w; 7w; 8w; 15w; 1w; 49w; 1w; 46w; 1w; 46w; 1w; 49w; 0w; 6w; 7w; 8w;
    15w; 1w; 49w; 1w; 47w; 1w; 47w; 1w; 49w; 0w; 6w; 7w; 8w; 15w; 1w; 49w;
    1w; 48w; 1w; 48w; 1w; 49w; 0w; 6w; 1w; 0w; 8w; 8w; 8w; 8w; 1w; 46w;
    8w; 10w; 1w; 47w; 0w; 8w; 8w; 8w; 8w; 10w; 1w; 48w; 0w; 16w; 8w; 10w;
    1w; 49w; 0w; 24w; 7w; 8w; 13w; 1w; 4w; 0w; 0w; 1w; 3w; 1w; 0w; 6w;
    1w; 1w; 8w; 1w; 0w; 255w; 8w; 11w; 1w; 0w; 0w; 24w; 6w; 1w; 2w; 0w;
    0w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w;
    1w; 0w; 0w; 0w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w;
    1w; 3w; 0w; 0w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 0w; 6w; 1w;
    2w; 8w; 8w; 1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w;
    8w; 0w; 255w; 8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w;
    8w; 0w; 255w; 1w; 1w; 0w; 127w; 0w; 255w; 0w; 8w; 6w; 1w; 2w; 8w; 8w;
    1w; 2w; 8w; 10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 16w; 0w; 255w;
    8w; 3w; 8w; 0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 16w; 0w; 255w;
    1w; 1w; 0w; 127w; 0w; 255w; 0w; 16w; 6w; 1w; 2w; 8w; 8w; 1w; 2w; 8w;
    10w; 8w; 0w; 8w; 7w; 8w; 11w; 1w; 0w; 0w; 24w; 0w; 255w; 8w; 3w; 8w;
    0w; 8w; 2w; 8w; 7w; 8w; 11w; 1w; 3w; 0w; 24w; 0w; 255w; 1w; 1w; 0w;
    127w; 0w; 255w; 0w; 24w; 1w; 3w; 1w; 2w; 0w; 1w; 5w; 8w; 0w; 1w; 5w;
    0w; 15w; 0w; 0w; 3w; 2w; 1w; 19w; 1w; 3w; 0w
  ]
End

Theorem tiled_words_load:
  dkernel tiled_words = SOME tiled_kernel
Proof
  EVAL_TAC
QED
