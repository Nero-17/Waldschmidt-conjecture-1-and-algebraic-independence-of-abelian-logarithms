import Lean
import Q484.Crystal.ExceptionNeroConcrete
import Q484.Crystal.ExceptionNeroPhysicalJoint

set_option autoImplicit false

open Q484.Crystal
open scoped Classical
namespace NeroJoind31266b58930e8f4
theorem contract : (∀ {K : Type} [Field K] [CharZero K] (w : K), w^2 = -3 → (exceptionFourMatrix (neroConcreteNormalize (neroConcreteP w)) (neroConcreteNormalize (neroConcreteQ w))).det ≠ 0) := @Q484.Crystal.exceptionNeroConcreteNormalized
theorem downstream {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω] (u₀ : K) (hu₀ : u₀^2 = -3) : (∃ r s : Fin 4 → Fin 5 → K, (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead (neroConcreteNormalize (neroConcreteP u₀)) (neroConcreteNormalize (neroConcreteQ u₀)) (r d) (fun _arg => u) = u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) ∧ (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead (neroConcreteNormalize (neroConcreteP u₀)) (neroConcreteNormalize (neroConcreteQ u₀)) (s d) (fun _arg => u) = u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) ∧ ∀ (S : Submodule K ((I → NeroSL K) → K)) (M n : I → ℕ) (t k : Ω → I → ℕ) (_hyp0 : ∀ ω i, t ω i ≤ n i) (_hyp1 : ∀ ω i, k ω i ≤ t ω i) (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K) (_hyp2 : ∀ A F, F ∈ S → neroRightTranslate A F ∈ S) (_hyp3 : ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S) (d J l k₀ : I → ℕ) (_hyp4 : ∀ i, J i ≤ d i) (_hyp5 : ∀ i, d i ≤ n i) (_hyp6 : ∀ i, k₀ i ≤ d i) (D : ∀ i, Fin (d i-J i) → Fin 4) (v : ∀ i, Fin (d i-J i) → Fin 4 → Fin 2 → K) (a : ∀ i, Fin (J i) → Fin 2) (w : ∀ i, Fin (l i-4*(d i-J i)) → Fin 2 → K) (e : ∀ i, Fin (l i-4*(d i-J i)) → Fin 2) (_hyp7 : ∀ i, 3*(d i-J i)+(l i-4*(d i-J i))+J i ≤ M i ∧ Even (3*(d i-J i)+(l i-4*(d i-J i))+J i)), (fun g : I → NeroSL K => (∑ ω, (if t ω = d ∧ k ω = k₀ then c ω else 0) * ∏ i, ∏ j, ℓ ω i (neroPhysicalH (neroConcreteNormalize (neroConcreteP u₀)) (neroConcreteNormalize (neroConcreteQ u₀)) r s (D i) (v i) (a i) (g i) j)) * ∏ i, neroPhysicalP (w i) (e i) (g i)) ∈ S) := Q484.Crystal.exceptionNeroPhysicalJoint (I := I) (Ω := Ω) (neroConcreteNormalize (neroConcreteP u₀)) (neroConcreteNormalize (neroConcreteQ u₀)) (Q484.Crystal.exceptionNeroConcreteNormalized u₀ hu₀)
end NeroJoind31266b58930e8f4

open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    let actual ← getConstInfo `Q484.Crystal.exceptionNeroConcreteNormalized
    let expected ← getConstInfo `NeroJoind31266b58930e8f4.contract
    unless actual.levelParams.length == expected.levelParams.length do
      throwError "universe arity drift"
    let actualType := actual.type.instantiateLevelParams actual.levelParams
      (expected.levelParams.map Level.param)
    unless ← isDefEq actualType expected.type do
      throwError "target type drift"
    let .thmInfo joined ← getConstInfo `NeroJoind31266b58930e8f4.downstream
      | throwError "missing downstream theorem"
    let body := joined.value.getLambdaBody
    unless body.isApp && body.getAppFn'.isConstOf `Q484.Crystal.exceptionNeroPhysicalJoint do
      throwError "missing direct application"
    unless body.getAppArgs.any (fun a => a.getAppFn'.isConstOf `Q484.Crystal.exceptionNeroConcreteNormalized) do
      throwError "consumer argument does not invoke the target"

    IO.println "NERO_JOIN_OK d31266b58930e8f415fc4ff22b80927aeecea5b07477eec325aec0892975c3f1"

#print axioms Q484.Crystal.exceptionNeroConcreteNormalized
#print axioms NeroJoind31266b58930e8f4.contract
#print axioms NeroJoind31266b58930e8f4.downstream
