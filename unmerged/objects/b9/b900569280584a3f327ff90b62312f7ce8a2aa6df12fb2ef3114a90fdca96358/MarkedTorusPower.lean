import Q484.MixedFull.MarkedTorusSymbol

namespace Q484.Mixed
variable {d : ℕ}

theorem markedTaylor_power (z : ℂ) (cut : ℕ) :
    ‖∑ h ∈ Finset.range (cut + 1), z^h / (h.factorial : ℂ)‖ ≤ (1 + ‖z‖)^cut := by
  have hg : (∑ h ∈ Finset.range (cut + 1), ‖z‖^h) ≤ (1 + ‖z‖)^cut := by
    induction cut with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', pow_succ (1 + ‖z‖), pow_zero]
      simp only [pow_succ, ← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right ih (norm_nonneg z)
      have hp : 1 ≤ (1 + ‖z‖)^n := one_le_pow₀ (by simp)
      linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hg)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n))

theorem markedTorusSymbol_power_ball (s L : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ)
    (cut : ℕ) (x : Fin d → ℝ) {ρ : ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    AnalyticOnNhd ℂ (markedTorusSymbol s L b cut) (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
    ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ,
      ‖markedTorusSymbol s L b cut y‖ ≤ Real.exp (‖L‖ * (1 + ρ)) *
        (1 + ‖s‖ * ‖b‖ * (1 + ρ))^cut := by
  refine ⟨fun y _ => markedTorusSymbol_analytic s L b cut y, fun y hy => ?_⟩
  have hc : ‖fun j => (x j : ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i).1] using (hx i).2
  have hd := Metric.mem_closedBall.mp hy
  rw [dist_eq_norm] at hd
  have h : ‖y‖ ≤ 1 + ρ := by
    simpa only [sub_add_cancel, add_comm ρ] using
      ((norm_add_le (y - fun j => (x j : ℂ)) (fun j => (x j : ℂ))).trans (add_le_add hd hc))
  unfold markedTorusSymbol
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((L.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))))
      ((markedTaylor_power _ _).trans ?_) (norm_nonneg _) (Real.exp_pos _).le
  refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) _
  rw [norm_mul, mul_right_comm ‖s‖]
  exact mul_le_mul_of_nonneg_right ((s.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _)

end Q484.Mixed
