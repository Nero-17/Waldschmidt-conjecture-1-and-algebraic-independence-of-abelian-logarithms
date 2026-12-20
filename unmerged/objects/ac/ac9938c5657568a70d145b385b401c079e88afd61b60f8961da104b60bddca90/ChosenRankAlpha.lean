import Mathlib
namespace Q484.ReceivingFull
theorem chosen_deleted_alpha (j y : ℕ) {R : ℝ} (hR : 2^40 ≤ R) :
    ((j * (y / ⌊R⌋₊^40) : ℕ) : ℝ) * R^31 ≤ ((j*y : ℕ) : ℝ) := by
  have h : 1 ≤ R := by linarith
  have hf : R ≤ 2 * (⌊R⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one R]
  have hp : R^31 ≤ (⌊R⌋₊ : ℝ)^40 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^40 by norm_num)
    calc
      2^40 * R^31 ≤ R^9 * R^31 := mul_le_mul_of_nonneg_right
        (hR.trans (le_self_pow₀ h (by decide : 9 ≠ 0))) (by positivity)
      _ = R^40 := (pow_add R 9 31).symm
      _ ≤ (2 * (⌊R⌋₊ : ℝ))^40 := pow_le_pow_left₀ (by linarith) hf _
      _ = _ := mul_pow _ _ _
  refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast (show j * (y / ⌊R⌋₊^40) * ⌊R⌋₊^40 ≤ j*y by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem chosen_lift_rank_alpha {A B : Type} [Fintype A] [Fintype B]
    {R : ℝ} (hR : 2^40 ≤ R) {r c s : ℕ}
    (hLift : (r:ℝ)*R^31 ≤ ((Fintype.card A * (Fintype.card B / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (A × B) : ℝ) * (2 * (c:ℝ) + 2 * (s:ℝ))) :
    (r:ℝ)*R^31 ≤ (Fintype.card (A × B) : ℝ) * (1 + 2 * (c:ℝ) + 2 * (s:ℝ)) := by
  refine hLift.trans ?_
  rw [Fintype.card_prod, add_assoc (1:ℝ), mul_add _ (1:ℝ), mul_one]
  exact add_le_add (chosen_deleted_alpha _ _ hR) le_rfl
#print axioms chosen_lift_rank_alpha
end Q484.ReceivingFull
