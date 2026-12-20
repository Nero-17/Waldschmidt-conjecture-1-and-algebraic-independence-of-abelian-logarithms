import Mathlib
namespace Q484.Checker
open Lean Elab Command

def signatures (target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == target)
    | throwError "module not found: {target}"
  let some data := env.header.moduleData[idx]? | throwError "module data missing"
  liftTermElabM do
    for ci in data.constants do
      if let .thmInfo thm := ci then
        let ty := (← Meta.ppExpr thm.type).pretty 160
        IO.println ("Q484_TYPE " ++ (toJson [target.toString, thm.name.toString, ty]).compress)
    IO.println ("Q484_TYPES_END " ++ target.toString)
end Q484.Checker
