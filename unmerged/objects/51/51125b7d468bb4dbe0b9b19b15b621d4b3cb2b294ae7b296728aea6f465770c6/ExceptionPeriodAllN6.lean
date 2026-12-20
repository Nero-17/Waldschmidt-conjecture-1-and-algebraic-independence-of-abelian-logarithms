import Q484.Crystal.ExceptionPeriod79N6
import Q484.Crystal.ExceptionMapFamilyN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionPeriodAllN6 [DecidableEq α] (p : ℕ) (cls : α → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) (u : ∀ i, κ → Module.End K (H i))
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i d) a c ∈ Set.range (algebraMap k K)) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    ∀ {D : Type} [AddCommGroup D] [Module ℚ D]
      (ρ : α → D →ₗ[ℚ] Matrix (Fin 2) (Fin 2) K)
      (basis : κ → D), Submodule.span ℚ (Set.range basis) = ⊤ →
    (∀ i d, N i d = ρ i (basis d)) →
    let full := fun i d => ρ i d
    (p ≠ 3 → ∀ i j, cls i ≠ cls j → (5 : Cardinal) ≤
      Algebra.trdeg k (periodField k (endoEntries full) {i,j})) →
    (p = 3 → ∀ i, (3 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries full) {i})) →
    let exceptional := {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)}
    (cls '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro N D _ _ ρ basis span realize full pair single
  apply exceptionPeriod79N6 k p cls E H w b e u ha
  · intro hp i j hij
    have lower := pair hp i j hij
    unfold full at lower
    rw [exceptionMapFamilyN6 k N ρ basis span realize] at lower
    exact lower
  · intro hp i
    have lower := single hp i
    unfold full at lower
    have hi : (⋃ j ∈ ({i} : Finset α), endoEntries N j) = endoEntries N i := by
      ext z
      simp
    rw [exceptionMapFamilyN6 k N ρ basis span realize, periodField, hi] at lower
    exact lower

#print axioms exceptionPeriodAllN6
end Q484.Crystal
