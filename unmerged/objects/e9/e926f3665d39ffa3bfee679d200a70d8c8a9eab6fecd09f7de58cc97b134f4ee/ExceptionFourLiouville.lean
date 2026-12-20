import Mathlib
open Lean Elab Command
run_cmd liftTermElabM do
  let mut msg := ""
  for n in [``IsLocalization.exist_integer_multiples, ``IsLocalization.exist_integer_multiples_of_finite, ``Algebra.coe_norm_int, ``Algebra.norm_localization, ``NumberField.of_module_finite] do
    let t ← getConstInfo n
    msg := msg ++ "\n" ++ (← Meta.ppExpr t.type).pretty
  logError (msg.replace "\n" " ")
