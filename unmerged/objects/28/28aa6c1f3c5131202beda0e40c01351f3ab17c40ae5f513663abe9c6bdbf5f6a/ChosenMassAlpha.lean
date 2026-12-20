import Mathlib
namespace Q484.ReceivingFull

theorem chosen_mass_alpha {Y V : Type} [Fintype Y] [Fintype V]
    {D factor : ℕ} {polyArch archLift a b c d : ℝ}
    (hy : (Fintype.card Y : ℝ) ≤ (2:ℝ)^a)
    (hb : (D:ℝ)+1 ≤ (2:ℝ)^b)
    (hc : archLift ≤ (2:ℝ)^c)
    (hd : max 1 (3*(factor:ℝ)) ≤ (2:ℝ)^d) :
    (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card V *
      ((2:ℝ)^polyArch + archLift) * (max 1 (3*(factor:ℝ)))^D) ≤
    (2:ℝ)^(a + b * Fintype.card V + max polyArch c + 1 + d * D) := by
  have hs : (2:ℝ)^polyArch + archLift ≤ (2:ℝ)^(max polyArch c + 1) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, mul_two]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _))
      (hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)))
  calc
    _ ≤ (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card V *
        (2:ℝ)^(max polyArch c + 1) * (max 1 (3*(factor:ℝ)))^D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) (by positivity)
    _ ≤ (2:ℝ)^a * (((2:ℝ)^b)^Fintype.card V *
        (2:ℝ)^(max polyArch c + 1) * ((2:ℝ)^d)^D) :=
      mul_le_mul hy (mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_assoc]

#print axioms chosen_mass_alpha
end Q484.ReceivingFull
