import JQAppCosts
namespace Q484
open Real

theorem selector_log_excess_bound {a l U : ℝ}
    (ha : 0 < a) (hal : a ≤ 2 * l) (hU : 1 ≤ U) :
    a * logb 2 (1 + (2 : ℝ) ^ (-350 * l * logb 2 U / a)) ≤
      2 * l * logb 2 (1 + U ^ (-175 : ℝ)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hu : 0 < U := by linarith
  have hlog : 0 ≤ log U := log_nonneg hU
  have hp : (2 : ℝ) ^ (-350 * l * logb 2 U / a) ≤ U ^ (-175 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hu, Real.exp_le_exp]
    unfold Real.logb
    calc
      log 2 * (-350 * l * (log U / log 2) / a) =
          (-350 * l * log U) / a := by
            field_simp [h2.ne', ha.ne']
            <;> ring
      _ ≤ log U * (-175) := by
        apply (div_le_iff₀ ha).2
        nlinarith [mul_le_mul_of_nonneg_right hal hlog]
  have hn : 0 ≤ logb 2 (1 + U ^ (-175 : ℝ)) := by
    unfold Real.logb
    exact div_nonneg (log_nonneg
      (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))) h2.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hal hn)
  apply mul_le_mul_of_nonneg_left _ ha.le
  unfold Real.logb
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (show 0 < 1 + (2 : ℝ) ^ (-350 * l * logb 2 U / a) by positivity) (add_le_add le_rfl hp)) h2.le

theorem selector_sum_absorb {ι : Type*} (s : Finset ι)
    (a l excess : ι → ℝ) {U w t γ A x : ℝ}
    (hU : 1 ≤ U) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hal : ∀ i ∈ s, a i ≤ 2 * l i)
    (hs : ∑ i ∈ s, l i ≤ U)
    (hz : ∀ i ∈ s, a i = 0 → excess i ≤ 0)
    (hp : ∀ i ∈ s, 0 < a i → excess i ≤
      a i * logb 2 (1 + (2 : ℝ) ^ (-350 * l i * logb 2 U / a i)))
    (hx : x ≤ w - t * γ / 2 + A * U + ∑ i ∈ s, excess i) :
    x ≤ w - t * γ / 2 + (A + 2) * U := by
  have hpow : U ^ (-175 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
  have hlog : logb 2 (1 + U ^ (-175 : ℝ)) ≤ 1 := by
    unfold Real.logb
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    rw [one_mul]
    have hu : 0 < U := by linarith
    exact Real.log_le_log (by positivity) (by linarith)
  have hsum : ∑ i ∈ s, excess i ≤ 2 * U := by
    calc
      _ ≤ ∑ i ∈ s, 2 * l i := by
        apply Finset.sum_le_sum
        intro i hi
        have hn := (ha i hi).trans (hal i hi)
        rcases (ha i hi).eq_or_lt with he | he
        · exact (hz i hi he.symm).trans hn
        · exact ((hp i hi he).trans (selector_log_excess_bound he (hal i hi) hU)).trans
            (mul_le_of_le_one_right hn hlog)
      _ = 2 * ∑ i ∈ s, l i := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * U := mul_le_mul_of_nonneg_left hs (by norm_num)
  linarith only [hx, hsum]
end Q484

