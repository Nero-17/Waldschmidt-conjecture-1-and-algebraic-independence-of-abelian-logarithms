import Mathlib

namespace Q484.QuantTheta

theorem towerDeleted {R : ℝ} (hR : 2^31 ≤ R) (J : Type) {Y : Type}
    [Fintype J] [Fintype Y] (bad : Finset Y)
    (hbad : bad.card * ⌊R⌋₊^40 ≤ Fintype.card Y) :
    ((Fintype.card J * bad.card : ℕ) : ℝ) ≤ 1 * (R^30)⁻¹ * Fintype.card (J × Y) := by
  have hr : 2 ≤ R := le_trans (by norm_num) hR
  have hf : R / 2 ≤ (⌊R⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one R]
  have hf₁ : 1 ≤ (⌊R⌋₊ : ℝ) := by linarith
  have hpow : R^30 ≤ (⌊R⌋₊ : ℝ)^40 := by
    calc
      R^30 ≤ (2 * (⌊R⌋₊ : ℝ))^30 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 2^30 * (⌊R⌋₊ : ℝ)^30 := mul_pow _ _ _
      _ ≤ (⌊R⌋₊ : ℝ) * (⌊R⌋₊ : ℝ)^30 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (⌊R⌋₊ : ℝ)^31 := (pow_succ' _ 30).symm
      _ ≤ _ := pow_le_pow_right₀ hf₁ (by norm_num)
  have hb : (bad.card:ℝ) * (⌊R⌋₊ : ℝ)^40 ≤ Fintype.card Y := by exact_mod_cast hbad
  rw [one_mul, inv_mul_eq_div, le_div_iff₀ (pow_pos (by linarith : 0 < R) _),
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans hb) (Nat.cast_nonneg _)

#print axioms towerDeleted
end Q484.QuantTheta
