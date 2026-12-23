import Mathlib

namespace Q484.Quant

theorem n15_theta_slack (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
  have hc : Continuous (fun t : ℝ =>
      ((1 + θ) * k + t) ^ (u - 1) * ((u - 1).factorial : ℝ)) := by
    fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hc (continuous_const (y := E)))
    (0 : ℝ) (by simpa only [Set.mem_setOf_eq, add_zero] using hE)
  have hsmall (t : ℝ) (ht : 0 < t) (htr : t < r) :
      ((1 + θ) * k + t) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htr
  exact ⟨r / 2, half_pos hr, hsmall _ (half_pos hr) (half_lt_self hr),
    fun δ hδ hδε => hsmall δ hδ (hδε.trans (half_lt_self hr))⟩

end Q484.Quant
