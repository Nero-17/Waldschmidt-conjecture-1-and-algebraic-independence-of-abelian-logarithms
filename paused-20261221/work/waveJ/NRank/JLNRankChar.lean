import JKCharSize

namespace Q484.PositiveSection

theorem cutoff_tail_moving (g c b : ℕ) {Y R m T : ℝ} {M : ℕ}
    (hY : 0 < Y) (hR : 1 ≤ R) (hm : 1 ≤ m) (hT : T ≤ m)
    (hscale : 4 * (Y + 1) ≤ R * Real.log 2)
    (hdegree : m * R ^ (b * (c + 1) + 1) ≤ (M : ℝ))
    (hfixed : Real.log Y + (g : ℝ) * Real.log (8 * ((g : ℝ) + 1) / Real.log 2)
      ≤ (M : ℝ) * (Real.log 2 / 8)) :
    Y * (M : ℝ)^g * Real.exp (Y * T * (((R ^ b)⁻¹) ^ c)⁻¹) *
      ((R ^ b)⁻¹)⁻¹ * (1/2 : ℝ)^M ≤ Real.exp (-(M : ℝ) * Real.log 2 / 2) := by
  have hr : 0 < R := by linarith
  have hm' : 0 < m := by linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hdegree
  let s : ℝ := 8 * ((g : ℝ) + 1) / Real.log 2
  have hs : 0 < s := by unfold s; positivity
  have he : s * Real.log 2 = 8 * ((g : ℝ) + 1) := div_mul_cancel₀ _ htwo.ne'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hs)
  rw [Real.log_div hpos.ne' hs.ne'] at hlog
  have hlinear : (g : ℝ) * ((M : ℝ) / s) ≤ (M : ℝ) * (Real.log 2 / 8) := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    calc
      _ ≤ ((g : ℝ) + 1) * M := by nlinarith
      _ = (M : ℝ) * (Real.log 2 / 8) * s := by
        linear_combination -(M : ℝ) / 8 * he
  have hbound := mul_le_mul_of_nonneg_left
    (show Real.log M ≤ (M : ℝ) / s + Real.log s by linarith)
    (Nat.cast_nonneg (α := ℝ) g)
  change Real.log Y + (g : ℝ) * Real.log s ≤ _ at hfixed
  have hscale' := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ m * R ^ (b * (c + 1)) by positivity)
  rw [pow_succ, ← mul_assoc] at hdegree
  have hdeg := mul_le_mul_of_nonneg_right hdegree htwo.le
  have hrb := Real.log_le_sub_one_of_pos (pow_pos hr b)
  have hsmall : R ^ b ≤ m * R ^ (b * (c + 1)) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hm)
    exact pow_le_pow_right₀ hR (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have hc : (R ^ b) ^ c ≤ R ^ (b * (c + 1)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hR (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have hterm := mul_le_mul_of_nonneg_left hc (show 0 ≤ Y * m by positivity)
  apply cutoff_tail_uniform hY hpos (by positivity) (Real.exp_pos _) hT
  rw [inv_pow, inv_inv, Real.log_inv, Real.log_exp]
  linarith

end Q484.PositiveSection
