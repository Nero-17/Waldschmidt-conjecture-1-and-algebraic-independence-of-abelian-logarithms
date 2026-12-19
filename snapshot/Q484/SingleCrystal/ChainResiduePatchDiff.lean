import Q484.SingleCrystal.ChainResiduePatch
import Q484.SingleCrystal.ChainResidueLocal
namespace Q484.Height.FW
open Complex Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 1000000

theorem chainResiduePatchDiff (V : Finset ℂ) (H : ℂ → ℂ) (R : ℝ) (χ : ℝ → ℝ)
    (hR : 0 < R) (hc : ContDiff ℝ 1 χ) (hz : ∀ r ≤ R/2, χ r = 0)
    (ho : ∀ r ≥ R, χ r = 1)
    (sep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 4*R ≤ ‖x-y‖)
    (ha : ∀ x ∈ V, ∀ z, 0 < ‖z-x‖ → ‖z-x‖ < 2*R → AnalyticAt ℂ H z)
    (z : ℂ) (reg : z ∉ V → AnalyticAt ℂ H z) :
    ContDiffAt ℝ 1 (residuePatch V χ H) z ∧
      fderiv ℝ (residuePatch V χ H) z 1 + I * fderiv ℝ (residuePatch V χ H) z I =
        ∑ x ∈ V, residueDensity χ H x z := by
  have outer (x : ℂ) (hx : x ∈ V) := (residueDensity_support hR hc hz ho (ha x hx)).2.2 z
  by_cases hf : ∀ x ∈ V, R < ‖z-x‖
  · have nz : z ∉ V := by
      intro h
      have := hf z h
      simp only [sub_self,norm_zero] at this
      exact hR.not_gt this
    rw [Finset.sum_eq_zero (fun x hx => outer x hx (hf x hx))]
    exact residuePatch_regular H ho hf (reg nz)
  push Not at hf
  obtain ⟨x,hx,near⟩ := hf
  have far (y : ℂ) (hy : y ∈ V) (hne : y ≠ x) : R < ‖z-y‖ := by
    have tri := dist_triangle x z y
    rw [dist_comm x z] at tri
    simp only [dist_eq_norm] at tri
    linarith [sep x hx y hy hne.symm]
  have he := residuePatch_near H ho hx far
  have loc := chainResidueLocalWide χ hc R hR hz H x (ha x hx) z (by linarith)
  rw [Finset.sum_eq_single_of_mem x hx (fun y hy hn => outer y hy (far y hy hn)),he.fderiv_eq]
  exact ⟨loc.1.congr_of_eventuallyEq he,loc.2⟩
#print axioms chainResiduePatchDiff
end Q484.Height.FW
