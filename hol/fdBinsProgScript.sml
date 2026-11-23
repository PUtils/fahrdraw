(* core/bins.pnk, fahrdraw's binner: each function a constant holding its body, bins_code their code-table entries, and bins_in
   saying a code table holds them. The Holmakefile rebuilds it when core/bins.pnk changes. *)
Theory fdBinsProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble gpuParseLib

val code = define_code "../core/bins.pnk";

Definition bins_code_def:
  bins_code = ^code
End

Definition bins_in_def:
  bins_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP bins_code n = SOME e ==> FLOOKUP c n = SOME e
End
