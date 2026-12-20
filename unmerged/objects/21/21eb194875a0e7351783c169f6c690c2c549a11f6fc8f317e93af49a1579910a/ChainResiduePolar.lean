import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
namespace Q484.JointCrystal
open MeasureTheory Real Set
open scoped ENNReal
theorem chainResiduePolar (G : ℂ → ℂ) (hc : Continuous G) (hs : HasCompactSupport G) :
    (∫ z, G z) = ∫ r in Ioi (0 : ℝ), r • ∫ θ in -π..π, G (circleMap 0 r θ) := by
  have hi := hc.integrable_of_hasCompactSupport hs (μ := volume)
  have h : IntegrableOn (fun p : ℝ × ℝ => p.1 • G (Complex.polarCoord.symm p))
      Complex.polarCoord.target volume := by
    refine ⟨?_, ?_⟩
    · apply Continuous.aestronglyMeasurable
      simp only [Complex.polarCoord_symm_apply]
      exact continuous_fst.smul (hc.comp (by fun_prop))
    · rw [hasFiniteIntegral_def]
      have hh := hi.hasFiniteIntegral
      rw [hasFiniteIntegral_def, ← Complex.lintegral_comp_polarCoord_symm] at hh
      refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hh
      filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet] with p hp
      rw [Complex.polarCoord_target] at hp
      have hp' : 0 ≤ p.1 := le_of_lt hp.1
      simp only [← ofReal_norm_eq_enorm, norm_smul,Real.norm_eq_abs,abs_of_nonneg hp',ENNReal.ofReal_mul hp',
        smul_eq_mul]
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target, p.1 • G (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target, Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod _ h]
  apply integral_congr_ae
  filter_upwards with r
  simp only [Complex.polarCoord_symm_apply, intervalIntegral.integral_of_le
    (show -π ≤ π by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
    circleMap_zero, Complex.exp_ofReal_mul_I, integral_smul]
#print axioms chainResiduePolar
end Q484.JointCrystal
