import Q484.MixedFull.MarkedDirections
import Q484.MixedFull.MarkedTorusBound

namespace Q484.Mixed
open Q484.Main Q484.Readout

variable {I T : Type} {d : ℕ}

theorem markLinear_norm (e : Fin d ≃ Letter (I ⊕ T)) : ‖markLinear e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact norm_le_pi_norm y (e.symm (.inl ()))

variable [Fintype T] {A B : ℝ}

theorem torusGridLinear_norm (e : Fin d ≃ Letter (I ⊕ T)) (a : T → ℤ)
    (ha : (∑ i, |(a i : ℝ)|) ≤ A) : ‖torusGridLinear e a‖ ≤ A * (2 * Real.pi) := by
  have hA : 0 ≤ A := le_trans (Finset.sum_nonneg fun i _ => abs_nonneg _) ha
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [torusGridLinear_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
      (by positivity : 0 ≤ 2 * Real.pi)) (norm_nonneg y)))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (by positivity)

theorem markedNode_norm (a : T → ℤ) (z : T → ℂ) (ha : (∑ i, |(a i : ℝ)|) ≤ A)
    (hB : 0 ≤ B) (hz : ∀ i, ‖z i‖ ≤ B) : ‖∑ i, (a i : ℂ) * z i‖ ≤ A * B := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha hB))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

theorem markedIntegerNode_norm (a : T → ℤ) (z : I ⊕ T → ℤ)
    (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hB : 0 ≤ B) (hz : ∀ i, |(z i : ℝ)| ≤ B) :
    ‖∑ i, (a i : ℂ) * (z (.inr i) : ℂ)‖ ≤ A * B := by
  exact markedNode_norm a (fun i => (z (.inr i) : ℂ)) ha hB fun i => by
    rw [Complex.norm_intCast]
    exact hz _

theorem markedDirection_budget (e : Fin d ≃ Letter (I ⊕ T)) (a : T → ℤ)
    (z : T → ℂ) (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hB : 0 ≤ B) (hz : ∀ i, ‖z i‖ ≤ B) :
    ‖torusGridLinear e a‖ + ‖markLinear e‖ * ‖∑ i, (a i : ℂ) * z i‖ ≤
      A * (2 * Real.pi + B) := by
  rw [mul_add]
  exact add_le_add (torusGridLinear_norm e a ha)
    ((mul_le_of_le_one_left (norm_nonneg _) (markLinear_norm e)).trans
      (markedNode_norm a z ha hB hz))

theorem markedDirection_ball (e : Fin d ≃ Letter (I ⊕ T)) (a : T → ℤ)
    (z : T → ℂ) (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hB : 0 ≤ B) (hz : ∀ i, ‖z i‖ ≤ B)
    (cut : ℕ) (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    let f := markedTorusSymbol (markLinear e) (torusGridLinear e a)
      (∑ i, (a i : ℂ) * z i) cut
    AnalyticOnNhd ℂ f (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
    ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ,
      ‖f y‖ ≤ Real.exp (A * (2 * Real.pi + B) * (1 + ρ)) := by
  obtain ⟨h, h'⟩ := markedTorusSymbol_ball (markLinear e) (torusGridLinear e a)
    (∑ i, (a i : ℂ) * z i) cut x (ρ := ρ) hx
  exact ⟨h, fun y hy => (h' y hy).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (markedDirection_budget e a z ha hB hz) (by positivity)))⟩

end Q484.Mixed

