import Mathlib

namespace Q484.Height
open Filter Topology

set_option maxHeartbeats 1200000
variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]

theorem rankStandardDifferential (E : WeierstrassCurve K) (w L : K → K)
    (hw : AnalyticAt K w 0) (hz : w 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, w t = t^3 + E.a₁*t*w t + E.a₂*t^2*w t +
      E.a₃*(w t)^2 + E.a₄*t*(w t)^2 + E.a₆*(w t)^3)
    (hl : deriv L 0 = 1)
    (hd : ∀ᶠ t in 𝓝[≠] 0, deriv L t = deriv (fun s => s / w s) t /
      (-2 / w t + E.a₁*t / w t + E.a₃)) :
    ∀ᶠ t in 𝓝 0, deriv L t *
      (1-E.a₁*t-E.a₂*t^2-2*E.a₃*w t-2*E.a₄*t*w t-3*E.a₆*(w t)^2) = 1 := by
  have hc : ContinuousAt (fun t => -2 + E.a₁*t + E.a₃*w t) 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
      (continuousAt_const.mul hw.continuousAt)
  rw [eventually_nhdsWithin_iff] at hd
  filter_upwards [hd,he,he.eventually_nhds,hw.eventually_analyticAt,
    hc.eventually_ne (show -2 + E.a₁*0 + E.a₃*w 0 ≠ 0 by rw [hz]; norm_num)]
    with t hdt eq eqn atw hn
  by_cases ht : t = 0
  · simp [ht,hl,hz]
  have wn : w t ≠ 0 := by
    intro h
    exact (pow_ne_zero 3 ht) (by simpa [h] using eq.symm)
  have dn : -2 / w t + E.a₁*t / w t + E.a₃ ≠ 0 := by
    intro h
    apply hn
    field_simp at h
    linear_combination h
  have dt := hasDerivAt_id' t
  have dw := atw.differentiableAt.hasDerivAt
  have de := (((((dt.pow 3).add ((dt.const_mul E.a₁).mul dw)).add
    (((dt.pow 2).const_mul E.a₂).mul dw)).add ((dw.pow 2).const_mul E.a₃)).add
      ((dt.const_mul E.a₄).mul (dw.pow 2))).add ((dw.pow 3).const_mul E.a₆)
  have dg := dw.unique (de.congr_of_eventuallyEq eqn)
  rw [hdt ht]
  change deriv ((fun s : K => s) / w) t / _ * _ = _
  rw [(dt.div dw wn).deriv, div_mul_eq_mul_div, div_eq_iff dn, one_mul]
  field_simp
  norm_num at dg ⊢
  linear_combination 3 * eq - t * dg

end Q484.Height
#print axioms Q484.Height.rankStandardDifferential




