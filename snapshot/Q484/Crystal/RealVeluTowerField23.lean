import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringRealVeluTowerField23 {K : Type*} [Field K] [CharZero K]
    {L F : IntermediateField ℚ K} (inc : L ≤ F)
    (D : IntermediateField F K)
    (finF : FiniteDimensional ℚ F) (finD : FiniteDimensional F D) :
    FiniteDimensional ℚ (D.restrictScalars ℚ) ∧
    F ≤ D.restrictScalars ℚ ∧ L ≤ D.restrictScalars ℚ ∧
    (∀ x : F, algebraMap D K (algebraMap F D x) = algebraMap F K x) ∧
    (∀ x : D, algebraMap (D.restrictScalars ℚ) K
      (⟨x.val, x.property⟩ : D.restrictScalars ℚ) = algebraMap D K x) ∧
    (∀ z : K, (∃ x : D, algebraMap D K x = z) ↔
      ∃ y : D.restrictScalars ℚ, algebraMap (D.restrictScalars ℚ) K y = z) := by
  letI : FiniteDimensional ℚ F := finF
  letI : FiniteDimensional F D := finD
  have h : F ≤ D.restrictScalars ℚ := by
    intro x hx
    exact D.algebraMap_mem (⟨x, hx⟩ : F)
  refine ⟨?_, h, inc.trans h, fun _ => rfl, fun _ => rfl, ?_⟩
  · exact FiniteDimensional.trans ℚ F D
  · intro z
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x.val, x.property⟩, hx⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨y.val, y.property⟩, hy⟩

#print axioms firstDeuringRealVeluTowerField23
end Q484.Crystal.NeroFirstCopy
