import Q484.MixedFull.MarkedTorusSymbol
import Q484.Arch.Taylor

namespace Q484.Mixed
variable {d : ℕ}

theorem markedTorusSymbol_norm (s L : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ)
    (cut : ℕ) (y : Fin d → ℂ) :
    ‖markedTorusSymbol s L b cut y‖ ≤ Real.exp ((‖L‖ + ‖s‖ * ‖b‖) * ‖y‖) := by
  unfold markedTorusSymbol
  rw [norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Q484.Arch.expTaylor_coeff_sum _ _)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, norm_mul, add_mul, mul_right_comm ‖s‖]
  exact add_le_add ((Complex.re_le_norm _).trans (L.le_opNorm y))
    (mul_le_mul_of_nonneg_right (s.le_opNorm y) (norm_nonneg _))

theorem markedTorusSymbol_ball (s L : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ)
    (cut : ℕ) (x : Fin d → ℝ) {ρ : ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    AnalyticOnNhd ℂ (markedTorusSymbol s L b cut) (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
    ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ,
      ‖markedTorusSymbol s L b cut y‖ ≤ Real.exp ((‖L‖ + ‖s‖ * ‖b‖) * (1 + ρ)) := by
  refine ⟨fun y _ => markedTorusSymbol_analytic s L b cut y, fun y hy => ?_⟩
  have hc : ‖fun j => (x j : ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i).1] using (hx i).2
  have hd := Metric.mem_closedBall.mp hy
  rw [dist_eq_norm] at hd
  refine (markedTorusSymbol_norm s L b cut y).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  simpa only [add_comm (fun j => (x j : ℂ)) (y - fun j => (x j : ℂ)), sub_add_cancel] using ((norm_add_le (fun j => (x j : ℂ))
    (y - fun j => (x j : ℂ))).trans (add_le_add hc hd))

theorem markedTorusSymbol_product_error (s L : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ)
    (cut : ℕ) (y : Fin d → ℂ) (f g : ℂ) {R B ε : ℝ}
    (hy : ‖y‖ ≤ R) (hf : ‖f‖ ≤ B) (hg : ‖f - g‖ ≤ ε)
    (hcut : 8 * (‖s‖ * R * ‖b‖) ≤ ((cut + 1 : ℕ) : ℝ)) :
    ‖f * Complex.exp (L y + s y * b) - g * markedTorusSymbol s L b cut y‖ ≤
      B * Real.exp (‖L‖ * R) * (1 / 2 : ℝ)^cut +
        ε * Real.exp ((‖L‖ + ‖s‖ * ‖b‖) * R) := by
  have hs : 8 * ‖s y * b‖ ≤ ((cut + 1 : ℕ) : ℝ) := by
    rw [norm_mul]
    refine le_trans ?_ hcut
    gcongr
    exact (s.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have he := Q484.Arch.expTaylor_error (s y * b) (cut + 1) hs
  rw [pow_succ, mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), mul_one] at he
  have hL : ‖Complex.exp (L y)‖ ≤ Real.exp (‖L‖ * R) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm _).trans ((L.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  have hM := (markedTorusSymbol_norm s L b cut y).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (by positivity)))
  rw [show f * Complex.exp (L y + s y * b) - g * markedTorusSymbol s L b cut y =
      f * Complex.exp (L y) * (Complex.exp (s y * b) -
        ∑ h ∈ Finset.range (cut+1), (s y * b)^h / (h.factorial : ℂ)) +
      (f - g) * markedTorusSymbol s L b cut y by
        rw [Complex.exp_add, markedTorusSymbol]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul (mul_le_mul hf hL (norm_nonneg _) ((norm_nonneg _).trans hf))
      he (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hf) (Real.exp_pos _).le))
    (mul_le_mul hg hM (norm_nonneg _) ((norm_nonneg _).trans hg))

end Q484.Mixed

