import Q484.Crystal.ExceptionPeriodBettiN6
import Q484.Crystal.ExceptionMapOriginN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionPeriodOriginN6 [DecidableEq α] (p : ℕ) (cls : α → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (exceptionMapOriginN6 (e i) (ρ i) (basis d)) a c ∈
      Set.range (algebraMap k K)) :
    let full := fun i d => LinearMap.toMatrix (w i) (w i)
      (ρ i d)
    (p ≠ 3 → ∀ i j, cls i ≠ cls j → (5 : Cardinal) ≤
      Algebra.trdeg k (periodField k (endoEntries full) {i,j})) →
    (p = 3 → ∀ i, (3 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries full) {i})) →
    let exceptional := {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)}
    (cls '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro full pair single
  let u := fun i => exceptionMapOriginN6 (e i) (ρ i)
  have eq : (fun i d => exceptionMapTransportN6 (w i) (e i) (u i) d) = full :=
    funext fun i => funext (exceptionMapOriginN6_return (w i) (e i) (ρ i))
  rw [← eq] at pair single
  exact exceptionPeriodBettiN6 k p cls E H w b e u basis span ha pair single

#print axioms exceptionPeriodOriginN6
end Q484.Crystal
