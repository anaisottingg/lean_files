import Lean
open Lean Elab Command

syntax (name := default_h) "#help" str : command

@[command_elab default_h]
def helpElab : CommandElab := λ stx =>
  match stx with
  | `(#help "#explode") => logInfo "Displays proof in a Fitch table"
  | _ => Elab.throwUnsupportedSyntax

-- info: Displays proof in a Fitch table
#help "#explode"





/-
syntax (name := shortcut_h) "#h" str : command

@[macro shortcut_h]
def helpMacro : Macro := λ stx =>
  match stx with
  | `(#h $x:str) => `(#help $x)
  | _ => Macro.throwUnsupported

#h "#explode"
-/
