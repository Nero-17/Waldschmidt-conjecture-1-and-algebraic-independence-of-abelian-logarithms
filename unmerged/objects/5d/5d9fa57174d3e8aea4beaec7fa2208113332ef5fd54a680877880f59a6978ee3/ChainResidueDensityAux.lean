import Q484.SingleCrystal.ChainResiduePolar
import Q484.SingleCrystal.ChainResidueSupport
namespace Q484.Height.FW
open MeasureTheory Real Set Metric Q484.JointCrystal
set_option maxHeartbeats 1800000
theorem chainResidueDensityAux {χ : ℝ → ℝ} {H : ℂ → ℂ} {x : ℂ} {R : ℝ}
    (c : ℂ) (hcirc : ∀ r : ℝ, 0 < r → r ≤ R → r • (∫ θ in -Real.pi..Real.pi, residueDensity χ H x (x + circleMap 0 r θ)) = ((deriv χ r : ℝ) : ℂ) * (2 * Real.pi) * c)
    (hR : 0 < R) (hc : ContDiff ℝ 1 χ) (hz : ∀ r ≤ R/2, χ r = 0)
    (ho : ∀ r ≥ R, χ r = 1) (hi : (∫ r in (0 : ℝ)..R, deriv χ r) = 1)
    (hH : ∀ z, 0 < ‖z-x‖ → ‖z-x‖ < 2*R → AnalyticAt ℂ H z) :
    (∫ z, residueDensity χ H x z) = 2 * Real.pi * c := by
  obtain ⟨hcont,_,hout⟩ := residueDensity_support hR hc hz ho hH
  have hs : HasCompactSupport (fun z => residueDensity χ H x (x+z)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R)
    intro z h
    apply hout
    simpa [mem_closedBall,dist_zero_right] using h
  rw [← integral_add_left_eq_self (residueDensity χ H x) x,
    chainResiduePolar (fun z => residueDensity χ H x (x+z)) (hcont.comp (continuous_const.add continuous_id)) hs]
  let f := fun r : ℝ => ((deriv χ r : ℝ) : ℂ) * (2*Real.pi) * c
  trans ∫ r in Ioi (0 : ℝ), (Ioc 0 R).indicator f r
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change 0 < r at hr
    by_cases h : r ≤ R
    · rw [indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr,h⟩)]
      exact hcirc r hr h
    · rw [indicator_of_notMem (show r ∉ Ioc 0 R from fun e => h e.2)]
      have hzero (θ : ℝ) : residueDensity χ H x (x + circleMap 0 r θ) = 0 := by
        apply hout
        simpa [norm_circleMap_zero,abs_of_pos hr] using lt_of_not_ge h
      simp only [hzero,intervalIntegral.integral_zero,smul_zero]
  · rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc 0 R ⊆ Ioi 0 from fun _ h => h.1)]
    rw [intervalIntegral.integral_of_le hR.le] at hi
    unfold f
    rw [integral_mul_const, integral_mul_const, integral_complex_ofReal, hi]
    simp
#print axioms chainResidueDensityAux
end Q484.Height.FW
