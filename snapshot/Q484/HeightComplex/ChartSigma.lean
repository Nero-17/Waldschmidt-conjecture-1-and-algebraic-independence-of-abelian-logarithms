import Q484.HeightComplex.ChartGrowth
import Q484.HeightFull.SigmaPeriods

namespace Q484.HeightComplex
open Q484.Height

variable {σ : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods σ Λ η)

include h in
theorem chart_shifted_sigma (K : Set ℂ) (hK : IsCompact K) (q : ℂ)
    (u : ℂ → ℂ) (hu : Continuous u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ {a | σ (a + q) = 0}, ε ≤ ‖z-p‖) → ‖u z / σ (z+q)‖ ≤ C / ε := by
  have hd (p : ℂ) : HasDerivAt (fun z => σ (z+q)) (deriv σ (p+q)) p := by
    simpa only [mul_one, Function.comp_def] using
      (h.diff (p+q)).hasDerivAt.comp p ((hasDerivAt_id' p).add_const q)
  exact chart_simple_quotient K hK u (fun z => σ (z+q)) hu
    (fun p => (hd p).differentiableAt) (fun p _ hp => by
      rw [(hd p).deriv]
      exact h.simple _ hp)

include h in
theorem chart_sigma_quotients (K : Set ℂ) (hK : IsCompact K) (q s : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ {a | σ a = 0}, ε ≤ ‖z-p‖) →
      (∀ p ∈ {a | σ (a+q) = 0}, ε ≤ ‖z-p‖) →
      ‖deriv σ z / σ z‖ ≤ C/ε ∧
      ‖s * (σ (z+q) / (σ z * σ q))‖ ≤ C/ε ∧
      ‖(s * (σ (z+q) / (σ z * σ q)))⁻¹‖ ≤ C/ε := by
  obtain ⟨a,ha,ha'⟩ := chart_simple_quotient K hK (deriv σ) σ
    (continuous_iff_continuousAt.mpr fun p => (h.diff.analyticAt p).deriv.continuousAt)
    h.diff (fun p _ => h.simple p)
  obtain ⟨b,hb,hb'⟩ := chart_simple_quotient K hK
    (fun z => (s / σ q) * σ (z+q)) σ
    (continuous_const.mul (h.diff.continuous.comp (continuous_id.add continuous_const)))
    h.diff (fun p _ => h.simple p)
  obtain ⟨c,hc,hc'⟩ := chart_shifted_sigma h K hK q (fun z => (σ q / s) * σ z)
    (continuous_const.mul h.diff.continuous)
  refine ⟨a+b+c, by positivity, ?_⟩
  intro z hz ε he he' h₀ h₁
  refine ⟨(ha' z hz ε he he' h₀).trans (div_le_div_of_nonneg_right (by linarith) he.le), ?_, ?_⟩
  · rw [show s * (σ (z+q) / (σ z * σ q)) = (s / σ q) * σ (z+q) / σ z by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
    exact (hb' z hz ε he he' h₀).trans (div_le_div_of_nonneg_right (by linarith) he.le)
  · rw [show (s * (σ (z+q) / (σ z * σ q)))⁻¹ = (σ q / s) * σ z / σ (z+q) by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
    exact (hc' z hz ε he he' h₁).trans (div_le_div_of_nonneg_right (by linarith) he.le)

end Q484.HeightComplex
