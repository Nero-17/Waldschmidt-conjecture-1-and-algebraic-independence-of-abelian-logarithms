import Q484.Crystal.TracePeriodPair

namespace Q484.JointCrystal
open Q484.Crystal Filter
open scoped Topology PeriodPair

theorem entry75GermY (pp : PeriodPair) (z : ℂ) (hz : z ∉ pp.lattice) :
    ∀ᶠ w in 𝓝[≠] z, ℘'[pp] w ≠ 0 := by
  apply (pp.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have eq := pp.analyticOnNhd_derivWeierstrassP.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℂ))) (trace_period_connected pp) hz h
  exact trace_period_not_const pp (fun _ hw => eq hw)

#print axioms entry75GermY
end Q484.JointCrystal
