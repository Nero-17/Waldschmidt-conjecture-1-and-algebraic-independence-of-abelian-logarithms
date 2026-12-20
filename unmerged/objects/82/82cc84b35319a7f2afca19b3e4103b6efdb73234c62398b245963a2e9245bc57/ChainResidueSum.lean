import Q484.SingleCrystal.ChainResidueSupport
import Q484.HeightComplex.MarkedRainerCompact
namespace Q484.Height.FW
open MeasureTheory Metric
set_option Elab.async false
theorem chainResidueSum (V : Finset ℂ) (D : Set ℂ) (χ : ℝ → ℝ) (H : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hc : ContDiff ℝ 1 χ) (hz : ∀ r ≤ R/2, χ r = 0)
    (ho : ∀ r ≥ R, χ r = 1)
    (sub : ∀ x ∈ V, ball x (2*R) ⊆ D)
    (hH : ∀ x ∈ V, ∀ z, 0 < ‖z-x‖ → ‖z-x‖ < 2*R → AnalyticAt ℂ H z)
    (value : ∀ x ∈ V, (∫ z, residueDensity χ H x z) = (2*Real.pi : ℂ)*res H x)
    (zero : (∫ z in D, ∑ x ∈ V, residueDensity χ H x z) = 0) :
    (∑ x ∈ V, res H x) = 0 := by
  have hi (x : ℂ) (hx : x ∈ V) : IntegrableOn (residueDensity χ H x) D := by
    obtain ⟨h,k,_⟩ := residueDensity_support hR hc hz ho (hH x hx)
    exact (h.integrable_of_hasCompactSupport k).integrableOn
  have hv (x : ℂ) (hx : x ∈ V) :
      (∫ z in D, residueDensity χ H x z) = (2*Real.pi : ℂ)*res H x := by
    rw [← value x hx]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z h
    apply (residueDensity_support hR hc hz ho (hH x hx)).2.2
    by_contra! le
    exact h (sub x hx (by rw [mem_ball,dist_eq_norm]; linarith))
  rw [integral_finsetSum _ hi,Finset.sum_congr rfl hv,← Finset.mul_sum] at zero
  exact (mul_eq_zero.mp zero).resolve_left (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
#print axioms chainResidueSum
end Q484.Height.FW
