import Mathlib
namespace Q484.Checker
open Lean Elab Command

private def showSignature (ty : Expr) : MetaM String := do
  let text := (← Meta.ppExpr ty).pretty 160
  if text.contains '⋯' then
    throwError "incomplete signature after enabling pp.deepTerms"
  return text

def signatures (target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == target)
    | throwError "module not found: {target}"
  let some data := env.header.moduleData[idx]? | throwError "module data missing"
  liftTermElabM do
    let mut theoremCount : Nat := 0
    let mut structureCount : Nat := 0
    let mut fieldCount : Nat := 0
    for ci in data.constants do
      if let .thmInfo thm := ci then
        let ty ← showSignature thm.type
        IO.println ("Q484_TYPE " ++ (toJson [target.toString, thm.name.toString, ty]).compress)
        theoremCount := theoremCount + 1
      if let .inductInfo ind := ci then
        if let some info := getStructureInfo? env ind.name then
          let ty ← showSignature ind.type
          let some ctor := ind.ctors.head? | throwError "structure without constructor"
          let ctorTy ← showSignature (← getConstInfo ctor).type
          IO.println ("Q484_STRUCTURE " ++ (toJson [target.toString, ind.name.toString, ty,
            ctor.toString, ctorTy, toString info.fieldInfo.size]).compress)
          structureCount := structureCount + 1
          for field in info.fieldInfo do
            let fieldTy ← showSignature (← getConstInfo field.projFn).type
            IO.println ("Q484_FIELD " ++ (toJson [target.toString, ind.name.toString,
              field.fieldName.toString, field.projFn.toString, fieldTy]).compress)
            fieldCount := fieldCount + 1
    IO.println ("Q484_TYPES_END " ++ (toJson [target.toString, toString theoremCount,
      toString structureCount, toString fieldCount]).compress)
end Q484.Checker
