import JAB12N5B3
namespace Q484.Tensor
theorem pairDirectionC19 {direction distance perturbation localization : ℝ}
    {P R loss : ℕ}
    (hd : direction ≤ distance + perturbation)
    (hdist : distance ≤ 1 / (2 : ℝ) ^ (2 * P))
    (hpert : perturbation ≤ 1 / (2 : ℝ) ^ (2 * P))
    (hloc : localization ≤ 1 / (2 : ℝ) ^ (P * R))
    (hR : 2 ≤ R) (hloss : loss + 2 ≤ P) :
    direction + localization ≤ 1 / (2 : ℝ) ^ (loss + P) := by
  have hPR : 2 * P ≤ P * R := by
    rw [Nat.mul_comm 2 P]
    exact Nat.mul_le_mul_left P hR
  have hpow : (2 : ℝ) ^ (2 * P) ≤ (2 : ℝ) ^ (P * R) :=
    pow_le_pow_right₀ (by norm_num) hPR
  have hloc' := hloc.trans (one_div_le_one_div_of_le (by positivity) hpow)
  have hexp : loss + P + 2 ≤ 2 * P := by omega
  have hpow' : (2 : ℝ) ^ (loss + P + 2) ≤ (2 : ℝ) ^ (2 * P) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hsmall := one_div_le_one_div_of_le (by positivity) hpow'
  have hfour : 4 * (1 / (2 : ℝ) ^ (loss + P + 2)) = 1 / (2 : ℝ) ^ (loss + P) := by
    rw [pow_add]
    field_simp <;> ring
  have hnonneg : 0 ≤ 1 / (2 : ℝ) ^ (loss + P + 2) := by positivity
  linarith
end Q484.Tensor
