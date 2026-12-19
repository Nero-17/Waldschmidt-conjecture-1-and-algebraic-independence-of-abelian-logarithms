import Q484.MixedSlots.ThreeShiftFixedRowsN7

namespace Q484.MixedSlots

theorem threeShiftRowBudgetN7 {r : ℝ} {c : ℕ} (hr : 64 ≤ r) (hc : (c : ℝ) ≤ r) :
    ⌈r^60⌉₊ + 2*c ≤ ⌈r^31⌉₊^2 := by
  have h1 : 1 ≤ r := by linarith
  have h60 : r ≤ r^60 := by
    simpa using (pow_le_pow_right₀ h1 (show 1 ≤ (60 : ℕ) by decide))
  have hsq : 3 ≤ r^2 := by nlinarith
  have hreal : r^60 + 2*(c : ℝ) ≤ (⌈r^31⌉₊ : ℝ)^2 := by
    calc
      _ ≤ r^60 * r^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ r^60 by positivity)]
      _ = (r^31)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (r^31)) 2
  have hcost : 2*c ≤ ⌈r^31⌉₊^2 := by
    have : 2*(c : ℝ) ≤ (⌈r^31⌉₊ : ℝ)^2 := by
      linarith [show 0 ≤ r^60 by positivity]
    exact_mod_cast this
  apply Nat.add_le_of_le_sub hcost
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub hcost, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  exact le_sub_iff_add_le.mpr hreal

theorem threeShiftRowMassN7 {α : Type*} {r : ℝ} {c : ℕ} {sample t : Finset α}
    (hr : 64 ≤ r) (hc : (c : ℝ) ≤ r) (card : sample.card = ⌈r^31⌉₊^2)
    (loss : sample.card ≤ t.card + 2*c) : ⌈r^60⌉₊ ≤ t.card := by
  have h := threeShiftRowBudgetN7 hr hc
  omega

theorem threeShiftRowTruncateN7 {α : Type*} {r : ℝ} {c : ℕ} {sample : Finset α}
    {good : α → Prop}
    (rows : ∀ s : Finset α, s ⊆ sample →
      ∃ t : Finset α, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧ ∀ y ∈ t, good y)
    {s : Finset α} (hs : s ⊆ sample) (size : ⌈r^60⌉₊ + 2*c ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ ⌈r^60⌉₊ ≤ t.card ∧ ∀ y ∈ t, good y := by
  obtain ⟨t, ht, loss, ok⟩ := rows s hs
  exact ⟨t, ht, by omega, ok⟩

#print axioms threeShiftRowBudgetN7
#print axioms threeShiftRowMassN7
#print axioms threeShiftRowTruncateN7
end Q484.MixedSlots
