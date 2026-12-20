import Lean
import Q484.Crystal.ExceptionNeroGateAtFour

set_option autoImplicit false

open Q484.Crystal
open scoped Classical
namespace NeroJoin5d6f29268d5a5377
theorem contract : (∀ {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω] (w : K) (hw : w^2 = -3) (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K) (d : I → ℕ) (t k : Ω → I → ℕ) (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i), ∃ R U : Fin 4 → Fin 5 → K, neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆ neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c)) := @Q484.Crystal.exceptionNeroGateAtFour
theorem downstream {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω] (w : K) (hw : w^2 = -3) (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K) (d : I → ℕ) (t k : Ω → I → ℕ) (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) : (∃ R U : Fin 4 → Fin 5 → K, ∀ Z ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U, ∃ (n : ℕ) (b : Fin n → K) (A : Fin n → I → NeroSL K) (G : Fin n → (I → NeroSL K) → K), (∀ j, G j ∈ neroEvenProducts K (fun i => 3*d i)) ∧ (∑ j, b j • neroRightTranslate (A j) (neroPolarFunction t k ℓ c * G j)) = Z) := Q484.Crystal.exceptionNeroGateFinite w ℓ c d t k (Q484.Crystal.exceptionNeroGateAtFour w hw ℓ c d t k ht et hk)
end NeroJoin5d6f29268d5a5377

open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    let actual ← getConstInfo `Q484.Crystal.exceptionNeroGateAtFour
    let expected ← getConstInfo `NeroJoin5d6f29268d5a5377.contract
    unless actual.levelParams.length == expected.levelParams.length do
      throwError "universe arity drift"
    let actualType := actual.type.instantiateLevelParams actual.levelParams
      (expected.levelParams.map Level.param)
    unless ← isDefEq actualType expected.type do
      throwError "target type drift"
    let .thmInfo joined ← getConstInfo `NeroJoin5d6f29268d5a5377.downstream
      | throwError "missing downstream theorem"
    let body := joined.value.getLambdaBody
    unless body.isApp && body.getAppFn'.isConstOf `Q484.Crystal.exceptionNeroGateFinite do
      throwError "missing direct application"
    unless body.getAppArgs.any (fun a => a.getAppFn'.isConstOf `Q484.Crystal.exceptionNeroGateAtFour) do
      throwError "consumer argument does not invoke the target"

    IO.println "NERO_JOIN_OK 5d6f29268d5a5377f407b34bf49a512e4bb42b025b066744f50e4de10d868093"

#print axioms Q484.Crystal.exceptionNeroGateAtFour
#print axioms NeroJoin5d6f29268d5a5377.contract
#print axioms NeroJoin5d6f29268d5a5377.downstream
