import Q484.HeightFull.SigmaPeriods
namespace Q484.Height.SigmaPeriods
open Filter Topology
noncomputable section
variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
include h in
theorem axisUnit :
    AnalyticAt ℂ (dslope S 0) 0 ∧ dslope S 0 0 = 1 ∧
    ∀ z : ℂ, z ≠ 0 → dslope S 0 z = S z / z := by
  refine ⟨(h.diff.analyticAt 0).dslope 0,by simp [dslope,h.one],?_⟩
  intro z hz
  simp [dslope,hz,slope_def_module,h.zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

def axisExtension (S : ℂ → ℂ) (p : ℂ × ℂ) :=
  dslope S 0 (p.1+p.2) / (dslope S 0 p.1 * dslope S 0 p.2)

include h in
theorem axisExtension_spec :
    AnalyticAt ℂ (axisExtension S) (0,0) ∧ axisExtension S (0,0) = 1 ∧
    (∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), axisExtension S p ≠ 0) ∧
    ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → z+w ≠ 0 →
      axisExtension S (z,w) = z*w*S (z+w)/((z+w)*S z*S w) := by
  obtain ⟨hu,hone,hquot⟩ := h.axisUnit
  have a : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0,0) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have b : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (0,0) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have ha : AnalyticAt ℂ (axisExtension S) (0,0) := by

    have lift (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f (0,0)) (h0 : f (0,0) = 0) :
        AnalyticAt ℂ (fun p => dslope S 0 (f p)) (0,0) := by
      have hh : AnalyticAt ℂ (dslope S 0) (f (0,0)) := by rwa [h0]
      exact hh.comp hf
    exact (lift (fun p => p.1+p.2) (a.add b) (by simp)).div
      ((lift _ a rfl).mul (lift _ b rfl)) (by simp [hone,h.one])
  have hv : axisExtension S (0,0) = 1 := by simp [axisExtension,hone,h.one]
  refine ⟨ha,hv,ha.continuousAt.eventually_ne (by rw [hv]; exact one_ne_zero),?_⟩
  intro z w hz hw hs
  change dslope S 0 (z+w) / (dslope S 0 z * dslope S 0 w) = _
  rw [hquot _ hs,hquot _ hz,hquot _ hw]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring
#print axioms axisExtension_spec
end
end Q484.Height.SigmaPeriods


