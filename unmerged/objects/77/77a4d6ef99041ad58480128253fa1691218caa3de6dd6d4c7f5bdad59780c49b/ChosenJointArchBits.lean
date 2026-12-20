import Q484.HeightFull.ChosenGridMass
namespace Q484.HeightGrid
set_option maxHeartbeats 1200000
noncomputable section

def jointArchBits (V : Type) [Fintype V] (Y D L T : ℕ) (B Z : ℝ) : ℝ :=
  max D (Real.logb 2 (max 1 (Y:ℝ)) +
    (Real.logb 2 ((D:ℝ)+1) * (((D:ℝ)+2) * Fintype.card V) +
      max (Real.logb 2 (max 1 B) + Real.logb 2 ((D:ℝ)+1) * L)
        (Real.logb 2 Z * T)))

theorem jointArchBits_bound (V : Type) [Fintype V] (Y D L T : ℕ) {B Z : ℝ}
    (hB : 0 ≤ B) (hZ : 0 < Z) :
    (D:ℝ) ≤ jointArchBits V Y D L T B Z ∧
    (Y:ℝ) * (gridMassFactor V D * max (B * ((D+1:ℕ):ℝ)^L) (Z ^ T)) ≤
      (2:ℝ)^jointArchBits V Y D L T B Z := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have h (A : ℝ) (ha : 0 < A) := Real.rpow_logb h2 (by norm_num) ha
  have hg : gridMassFactor V D =
      (2:ℝ)^(Real.logb 2 ((D:ℝ)+1) * (((D:ℝ)+2) * Fintype.card V)) := by
    rw [← mul_assoc, Real.rpow_mul_natCast h2.le, mul_add, Real.rpow_add h2,
      Real.rpow_mul_natCast h2.le, h _ (by positivity), Real.rpow_mul h2.le, h _ (by positivity),
      Real.rpow_two, pow_two, mul_pow, mul_pow]
    unfold gridMassFactor
    rw [add_comm 1 (D:ℝ)]
    ring
  unfold jointArchBits
  refine ⟨le_max_left _ _,le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _))⟩
  rw [Real.rpow_add h2, Real.rpow_add h2, ← hg, h _ (zero_lt_one.trans_le (le_max_left ..))]
  refine mul_le_mul (le_max_right ..) (mul_le_mul_of_nonneg_left (max_le ?_ ?_)
    (by unfold gridMassFactor; positivity)) (by unfold gridMassFactor; positivity) (by positivity)
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (le_max_left ..))
    rw [Real.rpow_add h2, Real.rpow_mul_natCast h2.le, h _ (by positivity),
      h _ (by positivity), Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (le_max_right ..))
    rw [Real.rpow_mul_natCast h2.le, h _ hZ]

#print axioms jointArchBits_bound
end
end Q484.HeightGrid
