import Mathlib

namespace Q484.JointCrystal

theorem cm_finite_field {F ι : Type*} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Finite ι] (x : ι → F) :
    ∃ K : IntermediateField ℚ F, NumberField K ∧ ∀ i, x i ∈ K := by
  letI : Finite (Set.range x) := (Set.finite_range x).to_subtype
  refine ⟨IntermediateField.adjoin ℚ (Set.range x), ?_, fun i =>
    IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  exact { to_charZero := inferInstance
          to_finiteDimensional := IntermediateField.finiteDimensional_adjoin
            (fun y _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral) }

end Q484.JointCrystal
