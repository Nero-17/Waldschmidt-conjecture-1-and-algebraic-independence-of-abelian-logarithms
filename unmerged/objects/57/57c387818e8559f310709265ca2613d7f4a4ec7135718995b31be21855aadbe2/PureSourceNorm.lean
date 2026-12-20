import Q484.QuantFull.PureColumn
import Q484.ChartPhysical.MixedSourceNorm
import Q484.ChartPhysical.MixedSourceRetained

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical
noncomputable section
variable {n dim l m : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
  (w : BoundedFrequency l m) (a : T → ℤ) (z : Fin n ⊕ T → ℂ)
  {A B P R : ℝ}

theorem pureColumnNorm :
    ‖pureColumnLinear e ιe w‖ ≤ (dim:ℝ) * Fintype.card T * (2 * Real.pi) * m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [pureColumnLinear_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : Fin dim × T, (2 * Real.pi * m) * ‖y‖ := by
      refine Finset.sum_le_sum fun p _ => ?_
      have h : |(pureColumnFreq e ιe w p : ℝ)| ≤ m := by
        exact_mod_cast pureColumnFreq_abs e ιe w p
      simp only [norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) (norm_le_pi_norm y _)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [Fintype.card_prod]; ring

theorem pureSourceNorm (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hB : 0 ≤ B)
    (hz : ∀ i, ‖z (.inr i)‖ ≤ B) :
    ‖pureColumnLinear e ιe w + sourceTorusLinear ιe a z‖ ≤
      (dim:ℝ) * Fintype.card T * (2 * Real.pi) * m + A * (2 * Real.pi + B) :=
  (norm_add_le _ _).trans (add_le_add (pureColumnNorm e ιe w) (mixedSourceNorm ιe a z ha hB hz))

theorem pureSourceNormScale (d₀ : ℕ) (hm : (m:ℝ) ≤ P * R^d₀)
    (ha : (∑ i, |(a i : ℝ)|) ≤ P * R^d₀) (hB : 0 ≤ B)
    (hz : ∀ i, ‖z (.inr i)‖ ≤ B)
    (hR : (dim:ℝ) * Fintype.card T * (2 * Real.pi) + (2 * Real.pi + B) ≤ R) :
    ‖pureColumnLinear e ιe w + sourceTorusLinear ιe a z‖ ≤ P * R^(d₀+1) := by
  refine (pureSourceNorm e ιe w a z ha hB hz).trans ?_
  rw [pow_succ, ← mul_assoc P, mul_comm (P * R^d₀) R]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hR ((Nat.cast_nonneg _).trans hm))
  rw [add_mul, mul_comm (2 * Real.pi + B)]
  exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl

theorem pureSourceRetained {S : Set (Fin l → ℝ)} {eta : ℝ} {L H bits J : ℕ}
    {v : Fin l → Fin l → ℂ} {f : (Fin l → ℂ) → ℂ}
    (h : retainedJets S eta L H bits J v
      (f * (fun y => Complex.exp ((pureColumnLinear e ιe w + sourceTorusLinear ιe a z) y)))) :
    retainedJets S eta L H bits J v
      (f * (fun y => Complex.exp (pureColumnLinear e ιe w y)) *
        (fun y => Complex.exp (sourceTorusLinear ιe a z y))) := by
  rw [mul_assoc]
  simpa only [ContinuousLinearMap.add_apply, Complex.exp_add, Pi.mul_def] using h

end
end Q484.QuantTheta
