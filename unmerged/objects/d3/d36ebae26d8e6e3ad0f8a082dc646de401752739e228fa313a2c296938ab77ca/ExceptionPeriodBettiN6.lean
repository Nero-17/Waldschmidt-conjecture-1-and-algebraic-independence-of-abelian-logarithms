import Q484.Crystal.ExceptionPeriodAllN6
import Q484.Crystal.ExceptionMapTransportN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionPeriodBettiN6 [DecidableEq α] (p : ℕ) (cls : α → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [AddCommGroup D] [Module ℚ D]
    (u : ∀ i, D →ₗ[ℚ] Module.End K (H i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i (basis d)) a c ∈
      Set.range (algebraMap k K)) :
    let full := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    (p ≠ 3 → ∀ i j, cls i ≠ cls j → (5 : Cardinal) ≤
      Algebra.trdeg k (periodField k (endoEntries full) {i,j})) →
    (p = 3 → ∀ i, (3 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries full) {i})) →
    let exceptional := {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)}
    (cls '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro full pair single
  exact exceptionPeriodAllN6 k p cls E H w b e (fun i d => u i (basis d)) ha
    (fun i => exceptionMapTransportN6 (w i) (e i) (u i))
    basis span (fun _ _ => rfl) pair single

#print axioms exceptionPeriodBettiN6
end Q484.Crystal

