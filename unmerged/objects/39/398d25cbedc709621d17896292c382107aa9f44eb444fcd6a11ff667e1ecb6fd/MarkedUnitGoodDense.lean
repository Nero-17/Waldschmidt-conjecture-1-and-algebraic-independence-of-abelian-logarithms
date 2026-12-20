import Q484.HeightFull.MarkedUnitRawOrder
namespace Q484.Height.SigmaPeriods
open Filter Topology
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h
theorem raw_good_period (z v q : ℂ) (a : ℤ × ℤ) :
    (sigmaRawNum S (z+Λ a) v q ≠ 0 ∧ sigmaRawDen S (z+Λ a) v q ≠ 0) ↔
      sigmaRawNum S z v q ≠ 0 ∧ sigmaRawDen S z v q ≠ 0 := by
  obtain ⟨c,hc,hn,hd⟩ := h.raw_period z v q a
  rw [hn,hd,mul_ne_zero_iff,mul_ne_zero_iff,and_iff_right hc,and_iff_right hc]

theorem raw_good_eventually (x v q : ℂ) (hv : S v ≠ 0) (hq : S q ≠ 0) (hvq : S (v+q) ≠ 0) :
    ∀ᶠ z in 𝓝[≠] x, sigmaRawNum S z v q ≠ 0 ∧ sigmaRawDen S z v q ≠ 0 := by
  have ne (t : ℂ) : ∀ᶠ z in 𝓝[≠] x, S (z+t) ≠ 0 := by
    have a : AnalyticAt ℂ (fun z => S (z+t)) x :=
      (h.diff.analyticAt _).comp (analyticAt_id.add analyticAt_const)
    apply a.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro e
    have he := analyticOrderAt_eq_top.mpr e
    rw [h.raw_shift_order] at he
    split at he <;> simp at he
  filter_upwards [ne 0, ne (v+q), ne q, ne v] with z hz hz' hq' hv'
  rw [add_zero] at hz
  simp [sigmaRawNum,sigmaRawDen,add_assoc,hz,hz',hq',hv',hv,hq,hvq]

theorem raw_good_dense (v q : ℂ) (hv : S v ≠ 0) (hq : S q ≠ 0) (hvq : S (v+q) ≠ 0) :
    Dense {z | sigmaRawNum S z v q ≠ 0 ∧ sigmaRawDen S z v q ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  have he : ∀ᶠ z in 𝓝[≠] x, z ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)
  exact (he.and (h.raw_good_eventually x v q hv hq hvq)).exists

#print axioms raw_good_dense
#print axioms raw_good_period
end Q484.Height.SigmaPeriods
