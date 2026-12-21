import JC19Pair
namespace Q484.Tensor
theorem perturbD19 {w b m P : ℕ} (h : 2 * P + (w + b + m) ≤ 2 * m ^ 3) :
    (w : ℝ) * Real.sqrt (b : ℝ) * m / (2 : ℝ) ^ (2 * m ^ 3) ≤
      1 / (2 : ℝ) ^ (2 * P) := by
  have hnat : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k
    exact_mod_cast (show k ≤ 2 ^ k from Nat.lt_two_pow_self.le)
  have hb : Real.sqrt (b : ℝ) ≤ (2 : ℝ) ^ b := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have hsquare : (2 : ℝ) ^ b ≤ ((2 : ℝ) ^ b) ^ 2 := by nlinarith
    exact (Real.sqrt_le_iff).2 ⟨by positivity, (hnat b).trans hsquare⟩
  have hnum : (w : ℝ) * Real.sqrt (b : ℝ) * m ≤ (2 : ℝ) ^ (w + b + m) := by
    rw [pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (hnat w) hb (Real.sqrt_nonneg _) (by positivity))
      (hnat m) (by positivity) (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (2:ℝ)^(2*P))).trans ?_
  rw [mul_comm, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem directionPerturbD19 {w b m P R loss : ℕ} {direction distance localization : ℝ}
    (h : 2 * P + (w + b + m) ≤ 2 * m ^ 3)
    (hd : direction ≤ distance + (w : ℝ) * Real.sqrt (b : ℝ) * m / (2 : ℝ) ^ (2 * m ^ 3))
    (hdist : distance ≤ 1 / (2 : ℝ) ^ (2 * P))
    (hloc : localization ≤ 1 / (2 : ℝ) ^ (P * R))
    (hR : 2 ≤ R) (hloss : loss + 2 ≤ P) :
    direction + localization ≤ 1 / (2 : ℝ) ^ (loss + P) :=
  pairDirectionC19 hd hdist (perturbD19 h) hloc hR hloss
end Q484.Tensor
