(* core/fd.pnk, fahrdraw's checker and encoder: each function a constant holding its body, core_code their code-table entries, and
   core_in saying a code table holds them. Holmake does not see core/fd.pnk: touch this file after editing it. *)
Theory fdCoreProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble gpuParseLib

val code = define_code "../core/fd.pnk";

Definition core_code_def:
  core_code = ^code
End

Definition core_in_def:
  core_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP core_code n = SOME e ==> FLOOKUP c n = SOME e
End
