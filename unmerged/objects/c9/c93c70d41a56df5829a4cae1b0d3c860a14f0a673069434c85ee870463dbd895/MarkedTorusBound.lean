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

end Q484.Mixed


