import Mathlib
namespace Q484.JointCrystal
open Complex Filter Topology
set_option maxHeartbeats 1600000
private theorem radialNormDerivative {x z : ℂ} (hne : z - x ≠ 0) (v : ℂ) :
    fderiv ℝ (fun w : ℂ => ‖w - x‖) z v = (v * star (z-x)).re / ‖z-x‖ := by
  have h := ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const x).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at h
  rw [h.fderiv]
  change (1 / (2 * ‖z-x‖)) * (2 • inner ℝ (z-x) v) = _
  have eq : inner ℝ (z-x) v = (v * star (z-x)).re := by
    rw [real_inner_eq_re_inner ℂ]
    rfl
  rw [eq,two_smul]
  ring

private theorem residueLocalAt (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (R : ℝ) (hR : 0 < R)
    (zero : ∀ r, r ≤ R/2 → χ r = 0)
    (H : ℂ → ℂ) (x : ℂ)
    (z : ℂ) (ha : 0 < ‖z-x‖ → AnalyticAt ℂ H z) :
    let G := fun w : ℂ => (χ ‖w-x‖ : ℂ) * H w
    ContDiffAt ℝ 1 G z ∧
    fderiv ℝ G z 1 + I * fderiv ℝ G z I =
      (↑(deriv χ ‖z-x‖) : ℂ) * ((z-x)/(‖z-x‖:ℂ)) * H z := by
  intro G
  by_cases he : z = x
  · subst z
    have eq : G =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds x (half_pos hR)] with w hw
      rw [Metric.mem_ball,dist_eq_norm] at hw
      simp only [G,zero _ hw.le,ofReal_zero,zero_mul]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq eq,by rw [eq.fderiv_eq]; simp⟩
  have hn := sub_ne_zero.mpr he
  have hr : ContDiffAt ℝ 1 (fun w : ℂ => ‖w-x‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ hn
  have hh := ha (norm_pos_iff.mpr hn)
  have hc : ContDiffAt ℝ 1 (fun w : ℂ => (χ ‖w-x‖ : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (hχ.contDiffAt.comp z hr)
  refine ⟨hc.mul (hh.contDiffAt.restrict_scalars ℝ),?_⟩
  have hd := (hχ.differentiable one_ne_zero ‖z-x‖).hasDerivAt.comp_hasFDerivAt z
    (hr.differentiableAt one_ne_zero).hasFDerivAt
  have hcast := ofRealCLM.hasFDerivAt.comp z hd
  have hH := hh.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have eval (v : ℂ) : fderiv ℝ G z v =
      (χ ‖z-x‖ : ℂ) * (v * deriv H z) +
      H z * ((↑(deriv χ ‖z-x‖) : ℂ) * ((v * star (z-x)).re / ‖z-x‖ : ℝ)) := by
    have hmul := (hcast.mul hH).fderiv
    change fderiv ℝ G z = _ at hmul
    rw [hmul]
    change (χ ‖z-x‖ : ℂ) * (v * deriv H z) + H z * (↑(deriv χ ‖z-x‖ *
      fderiv ℝ (fun w : ℂ => ‖w-x‖) z v) : ℂ) = _
    rw [radialNormDerivative hn,ofReal_mul]
  rw [eval,eval]
  simp only [star_def,one_mul,conj_re,I_mul_re,conj_im,neg_neg,ofReal_div]
  have hid := re_add_im (z-x)
  linear_combination ((↑(deriv χ ‖z-x‖) : ℂ) * H z / (‖z-x‖ : ℂ)) * hid + (↑(χ ‖z-x‖) * deriv H z) * I_sq

theorem chainResidueLocal (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (R : ℝ) (hR : 0 < R)
    (zero : ∀ r, r ≤ R/2 → χ r = 0)
    (H : ℂ → ℂ) (x : ℂ)
    (ha : ∀ z, 0 < ‖z-x‖ → ‖z-x‖ ≤ R → AnalyticAt ℂ H z)
    (z : ℂ) (hz : ‖z-x‖ < R) :
    let G := fun w : ℂ => (χ ‖w-x‖ : ℂ) * H w
    ContDiffAt ℝ 1 G z ∧
    fderiv ℝ G z 1 + I * fderiv ℝ G z I =
      (↑(deriv χ ‖z-x‖) : ℂ) * ((z-x)/(‖z-x‖:ℂ)) * H z := by
  exact residueLocalAt χ hχ R hR zero H x z (fun hp => ha z hp hz.le)

theorem chainResidueLocalWide (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (R : ℝ) (hR : 0 < R)
    (zero : ∀ r, r ≤ R/2 → χ r = 0)
    (H : ℂ → ℂ) (x : ℂ)
    (ha : ∀ z, 0 < ‖z-x‖ → ‖z-x‖ < 2*R → AnalyticAt ℂ H z)
    (z : ℂ) (hz : ‖z-x‖ < 2*R) :
    let G := fun w : ℂ => (χ ‖w-x‖ : ℂ) * H w
    ContDiffAt ℝ 1 G z ∧
    fderiv ℝ G z 1 + I * fderiv ℝ G z I =
      (↑(deriv χ ‖z-x‖) : ℂ) * ((z-x)/(‖z-x‖:ℂ)) * H z := by
  exact residueLocalAt χ hχ R hR zero H x z (fun hp => ha z hp hz)

#print axioms chainResidueLocal
#print axioms chainResidueLocalWide
end Q484.JointCrystal
