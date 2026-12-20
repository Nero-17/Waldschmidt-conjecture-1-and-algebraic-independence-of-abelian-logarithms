import Q484.JointCrystal.PairChartRadialN7
import Q484.Readout.RadialCauchy

namespace Q484.Arch
open Filter Topology

theorem pairDiscTaylorN7 (F : ℂ → ℂ) (c : ℕ → ℂ) {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (localSeries : ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun n => c n * t^n) (F t))
    (hd : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hb : ∀ t : ℂ, ‖t‖ ≤ r → ‖F t‖ ≤ B) (n : ℕ) :
    ‖c n‖ ≤ B / r^n := by
  have hf : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [localSeries] with t ht
    simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
      mul_comm] using ht
  have hu (j : ℕ) : c j = iteratedDeriv j F 0 / (j.factorial : ℂ) := by
    have he := hf.eq_formalMultilinearSeries hf.analyticAt.hasFPowerSeriesAt
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff j) he
  refine pairRadialCoeffN7 c F n hr ?_ ?_
  · intro z hz
    have ht := Complex.hasSum_taylorSeries_on_ball hd
      (show (r : ℂ) * z ∈ Metric.ball 0 R by
        simpa [norm_mul, hz, Real.norm_of_nonneg hr.le] using hrR)
    refine ht.congr_fun ?_
    intro j
    simp only [hu, sub_zero, smul_eq_mul, mul_pow, div_eq_inv_mul]
    ring
  · intro z hz
    apply hb
    simp [norm_mul, hz, Real.norm_of_nonneg hr.le]

#print axioms pairDiscTaylorN7
end Q484.Arch
