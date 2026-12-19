import Q484.MixedSlots.ThreeGridDRankBudgetN7

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

theorem threeShiftFloorSlackN7 {R : ℝ} (hr : 64 ≤ R) :
    2 * R^31 ≤ (⌊R⌋₊ : ℝ)^40 := by
  have h64 : 64 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hr)
  have hf : (64 : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast h64
  have hu : R ≤ 2 * (⌊R⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one R]
  have hp : 0 ≤ R := by linarith
  have hc : (2 : ℝ) * 2^31 ≤ (⌊R⌋₊ : ℝ)^9 :=
    le_trans (by norm_num : (2 : ℝ) * 2^31 ≤ 64^9) (pow_le_pow_left₀ (by norm_num) hf 9)
  calc
    _ ≤ 2 * (2 * (⌊R⌋₊ : ℝ))^31 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 31) (by norm_num)
    _ = 2 * 2^31 * (⌊R⌋₊ : ℝ)^31 := by rw [mul_pow, mul_assoc]
    _ ≤ (⌊R⌋₊ : ℝ)^9 * (⌊R⌋₊ : ℝ)^31 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← pow_add]

theorem threeShiftDeletedBudgetN7 {G J : Type} [Fintype G] [Fintype J]
    {R : ℝ} (hr : 64 ≤ R) (bad : Finset G) {old extra : ℕ}
    (hOld : old * ⌊R⌋₊^40 ≤ Fintype.card (J × G))
    (hExtra : extra ≤ Fintype.card J * bad.card)
    (hBad : bad.card * ⌊R⌋₊^40 ≤ Fintype.card G) :
    ((old + extra : ℕ) : ℝ) * R^31 ≤ Fintype.card (J × G) := by
  have h := threeGridDDeletedBudgetN7 (J:=J) bad hExtra hBad
  have hsum : (old + extra) * ⌊R⌋₊^40 ≤ 2 * Fintype.card (J × G) := by
    rw [add_mul, two_mul]
    exact Nat.add_le_add hOld h
  have hcast : ((old + extra : ℕ) : ℝ) * (⌊R⌋₊ : ℝ)^40 ≤
      2 * (Fintype.card (J × G) : ℝ) := by exact_mod_cast hsum
  have hu := (mul_le_mul_of_nonneg_left (threeShiftFloorSlackN7 hr)
    (Nat.cast_nonneg (α:=ℝ) (old + extra))).trans hcast
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc] at hu
  exact le_of_mul_le_mul_left hu (by norm_num)

#print axioms threeShiftFloorSlackN7
#print axioms threeShiftDeletedBudgetN7
end Q484.MixedSlots
