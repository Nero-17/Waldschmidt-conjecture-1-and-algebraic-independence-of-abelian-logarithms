import Mathlib

namespace Q484.Appendix25

/-- The final comparison in Appendix B, in natural logarithms.
The parameter c absorbs conversion of the linear saving to this base.
Any positive exponential lower growth rate a suffices. -/
theorem no_linear_rank_saving (A a c : ℝ) (k : ℕ)
    (hA : 0 < A) (ha : 0 < a) (hc : 0 < c) :
    ∃ H : ℝ, ∀ h E B r : ℝ, H ≤ h →
      Real.exp (a * h) ≤ E → 0 ≤ B →
      4 + B / E ≤ A * (1 + h) ^ k →
      3 * (2 : ℝ) ^ E / (4 + B / E) ≤ r →
      E * Real.log 2 - c * E < Real.log r := by
  refine ⟨max 1 (4 * (|Real.log A| + (k : ℝ) + 1) / (c * a ^ 2)), ?_⟩
  intro h E B r hH hE hB hpoly hr
  have hh : 1 ≤ h := (le_max_left _ _).trans hH
  have hp : 0 < h := by linarith
  have ep : 0 < E := (Real.exp_pos _).trans_le hE
  have threshold := (div_le_iff₀ (by positivity : 0 < c * a ^ 2)).mp
    ((le_max_right _ _).trans hH)
  have sq : (a * h / 2) ^ 2 ≤ E := by
    have t : a * h / 2 ≤ Real.exp (a * h / 2) :=
      le_trans (by linarith : a * h / 2 ≤ a * h / 2 + 1)
        (Real.add_one_le_exp (a * h / 2))
    calc
      _ ≤ (Real.exp (a * h / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
      _ = Real.exp (a * h) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ ≤ E := hE
  have cost : Real.log A + (k : ℝ) * h < c * E := by
    have h₁ := mul_le_mul_of_nonneg_right threshold hp.le
    have h₂ := mul_le_mul_of_nonneg_left sq hc.le
    have h₃ := mul_le_mul_of_nonneg_left hh (abs_nonneg (Real.log A))
    nlinarith only [h₁, h₂, h₃, hp, le_abs_self (Real.log A)]
  have denom : 0 < 4 + B / E := by positivity
  have loss : Real.log (4 + B / E) < c * E := by
    have bound := Real.log_le_log denom hpoly
    rw [Real.log_mul hA.ne' (by positivity), Real.log_pow] at bound
    have logh : Real.log (1 + h) ≤ h := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + h by positivity)]
    exact lt_of_le_of_lt (bound.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left logh (by positivity)))) cost
  have rank := Real.log_le_log (by positivity : 0 < 3 * (2 : ℝ) ^ E / (4 + B / E)) hr
  rw [Real.log_div (by positivity) denom.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at rank
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]

end Q484.Appendix25
