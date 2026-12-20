import Q484.SingleCrystal.ChainResidueDensityAux
import Q484.SingleCrystal.ChainResidueCircle
namespace Q484.Height.FW
open MeasureTheory Real Set Metric Q484.JointCrystal
set_option maxHeartbeats 1800000
theorem chainResidueDensity {χ : ℝ → ℝ} {H : ℂ → ℂ} {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hc : ContDiff ℝ 1 χ) (hz : ∀ r ≤ R/2, χ r = 0)
    (ho : ∀ r ≥ R, χ r = 1) (hi : (∫ r in (0 : ℝ)..R, deriv χ r) = 1)
    (hH : ∀ z, 0 < ‖z-x‖ → ‖z-x‖ < 2*R → AnalyticAt ℂ H z) :
    (∫ z, residueDensity χ H x z) = 2 * Real.pi * res H x := by
  refine chainResidueDensityAux (res H x) ?_ hR hc hz ho hi hH
  intro r hr h
  exact chainResidueCircle χ H x r hr (fun z hne hn =>
    hH z (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by linarith))
#print axioms chainResidueDensity
end Q484.Height.FW
