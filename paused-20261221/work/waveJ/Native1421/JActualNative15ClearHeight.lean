import JActualNative15ClearCoeff
namespace Q484.Quant
open MvPolynomial

theorem native15Clear_height {ι : Type} {c : ℕ} (hc : 0 < c) (r : ℕ)
    (q : MvPolynomial ι ℤ) {H : ℝ} (hH : 2 ≤ H)
    (hcoeff : ∀ e, |(q.coeff e : ℝ)| ≤ H) :
    ∀ e, |((native15Clear c r q).coeff e : ℝ)| ≤ H*(c:ℝ)^r := by
  have hc₁ : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  intro e
  rw [native15Clear_coeff]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow, Nat.abs_cast]
  exact mul_le_mul (hcoeff e) (pow_le_pow_right₀ hc₁ (Nat.sub_le _ _)) (by positivity) (by linarith)

theorem native15Clear_log {c : ℕ} (hc : 0 < c) (r : ℕ) {H D : ℝ}
    (hH : 2 ≤ H) (hD : 0 < D) :
    Real.log (H*(c:ℝ)^r) ^ D ≤
      (1 + (r:ℝ) * Real.log (c:ℝ) / Real.log 2) ^ D * Real.log H ^ D := by
  have hc₁ : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hcr : 1 ≤ (c:ℝ)^r := one_le_pow₀ hc₁
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH' : 0 < H := by linarith
  rw [← Real.log_pow]
  have hB : 0 < 1 + Real.log ((c:ℝ)^r) / Real.log 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Real.log_nonneg hcr) h₂.le)
  rw [← Real.mul_rpow hB.le (Real.log_nonneg (by linarith : 1 ≤ H))]
  apply Real.rpow_le_rpow (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hcr)) _ hD.le
  rw [Real.log_mul hH'.ne' (by positivity), add_mul,one_mul]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ h₂).mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) hH) (Real.log_nonneg hcr))

theorem native15Clear_uniform {c : ℕ} (hc : 0 < c) (r : ℕ) {D A : ℝ}
    (hD : 0 < D) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H →
      (2 : ℝ) ^ (A * Real.log (H*(c:ℝ)^r) ^ D) ≤ (2 : ℝ) ^ (C * Real.log H ^ D) := by
  have hc₁ : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hlog := Real.log_nonneg hc₁
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A * (1 + (r:ℝ) * Real.log (c:ℝ) / Real.log 2) ^ D, by positivity, ?_⟩
  intro H hH
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (native15Clear_log hc r hH hD) hA.le

#print axioms native15Clear_height
#print axioms native15Clear_uniform
end Q484.Quant
