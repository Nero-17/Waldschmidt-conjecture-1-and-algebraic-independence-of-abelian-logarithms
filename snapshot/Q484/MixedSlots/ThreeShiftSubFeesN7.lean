import Mathlib

namespace Q484.MixedSlots

theorem threeShiftSubFeesN7 {α : Type*} {sample t : Finset α}
    {b H Z : ℝ} {c : ℕ} (hH : 0 ≤ H) (ht : t ⊆ sample)
    (fees : 1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
      1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
      Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) :
    1 ≤ Z ∧ b + t.card * H ≤ (Z-1)*Real.log 2 ∧
      1 + c * (((t.card:ℝ)+1)^c * (((t.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
      Real.log ((t.card.factorial:ℝ)^c) / Real.log 2 ≤ Z := by
  have hc := Finset.card_le_card ht
  have hr : (t.card : ℝ) ≤ sample.card := by exact_mod_cast hc
  refine ⟨fees.1, le_trans ?_ fees.2.1, le_trans ?_ fees.2.2.1, le_trans ?_ fees.2.2.2⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_right hr hH) _
  · gcongr
  · have hf : (t.card.factorial : ℝ) ≤ sample.card.factorial := by
      exact_mod_cast Nat.factorial_le hc
    have hp : 0 < (t.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log (pow_pos hp c)
    gcongr

#print axioms threeShiftSubFeesN7

end Q484.MixedSlots
