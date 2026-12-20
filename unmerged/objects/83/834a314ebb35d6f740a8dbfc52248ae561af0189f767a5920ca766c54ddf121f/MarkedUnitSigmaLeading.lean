import Q484.HeightFull.MarkedUnitAxis
namespace Q484.Height.SigmaPeriods
open Filter Topology
noncomputable section
variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)

def sigmaLeading (S : ℂ → ℂ) (v q z : ℂ) :=
  dslope S 0 z * S v * S q * S (z+v+q) / (S (z+q)*S (v+q)*S (z+v))

include h in
theorem sigmaLeading_spec (v q : ℂ) (hv : S v ≠ 0) (hq : S q ≠ 0) (hs : S (v+q) ≠ 0) :
    AnalyticAt ℂ (sigmaLeading S v q) 0 ∧ sigmaLeading S v q 0 = 1 ∧
    (∀ᶠ z in 𝓝 0, sigmaLeading S v q z ≠ 0) ∧
    ∀ z : ℂ, z ≠ 0 → sigmaLeading S v q z =
      (S z * S v * S q * S (z+v+q) / (S (z+q)*S (v+q)*S (z+v))) / z := by
  obtain ⟨hu,hone,quot⟩ := h.axisUnit
  have shifted (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
      AnalyticAt ℂ (fun z => S (f z)) 0 := (h.diff.analyticAt (f 0)).comp hf
  have shift (a : ℂ) : AnalyticAt ℂ (fun z => z+a) 0 :=
    analyticAt_id.add analyticAt_const
  have ha : AnalyticAt ℂ (sigmaLeading S v q) 0 := by
    have num := ((hu.mul (analyticAt_const (v := S v))).mul
      (analyticAt_const (v := S q))).mul (shifted (fun z => z+v+q) ((shift v).add analyticAt_const))
    have den := ((shifted _ (shift q)).mul (analyticAt_const (v := S (v+q)))).mul (shifted _ (shift v))
    exact num.div den (by simp [hv,hq,hs])
  have h0 : sigmaLeading S v q 0 = 1 := by
    unfold sigmaLeading
    rw [hone,zero_add,zero_add]
    field_simp
  refine ⟨ha,h0,ha.continuousAt.eventually_ne (by rw [h0]; exact one_ne_zero),?_⟩
  intro z hz
  rw [sigmaLeading,quot z hz]
  simp only [div_eq_mul_inv]
  ring
#print axioms sigmaLeading_spec
end
end Q484.Height.SigmaPeriods
