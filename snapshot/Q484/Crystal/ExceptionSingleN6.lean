import Q484.Crystal.ExceptionPrimeBranches

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
variable (N : α → κ → Frame K)

theorem exceptionSingleN6
    (supply : ∀ i, ∃ x ∈ (⊥ : IntermediateField k K),
      ExceptionCanonicalSupply k N {i} 3 x) :
    ∀ i, 3 ≤ Algebra.trdeg k (cmOperatorField k (N i)) := by
  intro i
  obtain ⟨x, hx, data⟩ := supply i
  have h := (exceptionSupplyBounds k N {i} data).2.2 hx
  have hi : (⋃ j ∈ ({i} : Finset α), endoEntries N j) = endoEntries N i := by
    ext z
    simp
  rw [periodField, hi] at h
  have hc : ((3 * ({i} : Finset α).card : ℕ) : Cardinal) = 3 := by simp
  rw [hc] at h
  exact h.ge

#print axioms exceptionSingleN6
end Q484.Crystal
