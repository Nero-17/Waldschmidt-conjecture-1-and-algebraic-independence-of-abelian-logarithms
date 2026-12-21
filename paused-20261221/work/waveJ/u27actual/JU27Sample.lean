import JU27Divisor

namespace Q484.U27Actual

theorem sample_exceptional (m : ℕ) :
    let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
    let H := (2 : ℕ)^k - 1
    let B := ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊
    (H : ℤ) = (2 : ℤ)^k - 1 ∧
    (exceptional H B).card ≤ (k + 1) * (2 * B + 1) ∧
    (∀ s : Finset ℤ, s.card - (k + 1) * (2 * B + 1) ≤ (s \ exceptional H B).card) ∧
    ∀ w : ℤ, w ∉ exceptional H B → ∀ a : ℕ, a ∣ H + 1 →
      ∀ v : ℤ, w = (a : ℤ) * v → (B : ℤ) < |v| := by
  intro k H B
  have hpos : 1 ≤ (2 : ℕ)^k := one_le_pow₀ (by decide)
  have h : H + 1 = 2 ^ k := Nat.sub_add_cancel hpos
  refine ⟨?_, card_exceptional_pow_two B h, card_outside_exceptional_pow_two B h,
    fun _ hw => outside_exceptional hw⟩
  unfold H
  rw [Nat.cast_sub hpos, Nat.cast_pow]
  norm_num

end Q484.U27Actual
