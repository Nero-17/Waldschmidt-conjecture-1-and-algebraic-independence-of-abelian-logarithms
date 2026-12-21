import JPackSevenIntegerRing
import Mathlib
open scoped NNReal
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L)

theorem n7_norm_add_le (a b : M) (hab : ‖a‖ ≤ ‖b‖) : ‖a + b‖ ≤ ‖b‖ := by
  by_cases hb : b = 0
  · subst b
    simpa using hab
  have h : a / b ∈ n7_integer_ring M := by
    change ‖a / b‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hb)).mpr hab
  have hsum := (n7_integer_ring M).add_mem h (n7_integer_ring M).one_mem
  have ht : ‖a / b + 1‖ ≤ 1 := hsum
  rw [← div_self hb, ← add_div,norm_div] at ht
  exact (div_le_one (norm_pos_iff.mpr hb)).mp ht

def n7_norm_valuation : Valuation M ℝ≥0 where
  toFun a := ‖a‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' := by
    intro a b
    rcases le_total ‖a‖ ‖b‖ with h|h
    · exact le_max_of_le_right (show ‖a + b‖₊ ≤ ‖b‖₊ from n7_norm_add_le M a b h)
    · rw [add_comm a b]
      exact le_max_of_le_left (show ‖b + a‖₊ ≤ ‖a‖₊ from n7_norm_add_le M b a h)

theorem n7_valuation_ball (a : M) : n7_norm_valuation M a ≤ 1 ↔ a ∈ n7_integer_ring M := by
  rfl

theorem n7_valuation_large : ∃ a : M, 1 < n7_norm_valuation M a := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  refine ⟨algebraMap ℚ_[p] M a, ?_⟩
  change 1 < ‖algebraMap ℚ_[p] M a‖
  rw [norm_algebraMap']
  exact ha

end
end Q484.PackSeven
