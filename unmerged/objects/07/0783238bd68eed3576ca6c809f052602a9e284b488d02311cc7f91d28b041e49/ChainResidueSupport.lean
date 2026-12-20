import Q484.SingleCrystal.ChainResidueCutoff
namespace Q484.Height.FW
open Filter Topology Metric
set_option Elab.async false

noncomputable def residueDensity (χ : ℝ → ℝ) (H : ℂ → ℂ) (x z : ℂ) : ℂ :=
  ((deriv χ ‖z-x‖ : ℝ) : ℂ) * ((z-x)/(‖z-x‖ : ℂ)) * H z

theorem residueDensity_support {χ : ℝ → ℝ} {H : ℂ → ℂ} {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hc : ContDiff ℝ 1 χ) (hz : ∀ r ≤ R/2, χ r = 0)
    (ho : ∀ r ≥ R, χ r = 1)
    (hH : ∀ z, 0 < ‖z-x‖ → ‖z-x‖ < 2*R → AnalyticAt ℂ H z) :
    Continuous (residueDensity χ H x) ∧ HasCompactSupport (residueDensity χ H x) ∧
    ∀ z, R < ‖z-x‖ → residueDensity χ H x z = 0 := by
  have outer (z : ℂ) (h : R < ‖z-x‖) : residueDensity χ H x z = 0 := by
    have he : χ =ᶠ[𝓝 ‖z-x‖] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds h).mono fun r hr => ho r hr.le
    simp [residueDensity,he.deriv_eq]
  have inner (z : ℂ) (h : ‖z-x‖ < R/2) : residueDensity χ H x z = 0 := by
    have he : χ =ᶠ[𝓝 ‖z-x‖] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds h).mono fun r hr => hz r hr.le
    simp [residueDensity,he.deriv_eq]
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_,outer⟩
  · intro z
    have hn : ContinuousAt (fun w : ℂ => ‖w-x‖) z := by fun_prop
    by_cases hi : ‖z-x‖ < R/2
    · exact continuousAt_const.congr ((hn.eventually (eventually_lt_nhds hi)).mono
        fun w hw => (inner w hw).symm)
    by_cases he : R < ‖z-x‖
    · exact continuousAt_const.congr ((hn.eventually (eventually_gt_nhds he)).mono
        fun w hw => (outer w hw).symm)
    have hp : 0 < ‖z-x‖ := by linarith
    have hne : (‖z-x‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd := hc.continuous_deriv le_rfl
    have hcont := (hH z hp (by linarith)).continuousAt
    unfold residueDensity
    fun_prop
  · apply HasCompactSupport.intro (isCompact_closedBall x R)
    intro z hz'
    exact outer z (by simpa [mem_closedBall,dist_eq_norm] using hz')

#print axioms residueDensity_support
end Q484.Height.FW
