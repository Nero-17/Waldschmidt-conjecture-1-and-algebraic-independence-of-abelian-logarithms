import Q484.HeightFull.MarkedUnitRawPeriod
namespace Q484.Height.SigmaPeriods
open Filter Topology
variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}

theorem raw_dense (h : SigmaPeriods S Λ η) (d : ℂ → ℂ)
    (hd : ∀ z, AnalyticAt ℂ d z) (h0 : d 0 ≠ 0)
    (v q : ℂ) (hv : S v ≠ 0) (hq : S q ≠ 0) (hs : S (v+q) ≠ 0) :
    Dense {z | d z * sigmaRawNum S z v q ≠ 0} := by
  have ana : AnalyticOnNhd ℂ (fun z => d z * sigmaRawNum S z v q) Set.univ := by
    intro z _
    exact (hd z).mul ((((h.diff.analyticAt z).mul analyticAt_const).mul analyticAt_const).mul
      ((h.diff.analyticAt _).comp ((analyticAt_id.add analyticAt_const).add analyticAt_const)))
  intro z
  rw [mem_closure_iff_frequently]
  intro hz
  have ev : (fun t => d t * sigmaRawNum S t v q) =ᶠ[𝓝 z] fun _ => 0 :=
    hz.mono fun t ht => not_not.mp ht
  have eq := ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ z) ev
  have ct : ContinuousAt (fun t => S (t+v+q)) 0 :=
    h.diff.continuous.continuousAt.comp ((continuousAt_id.add_const v).add_const q)
  have near : S =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(hd 0).continuousAt.eventually_ne h0,
      ct.eventually_ne (by simpa using hs)] with t ht ht'
    by_contra hn
    exact (mul_ne_zero ht (mul_ne_zero (mul_ne_zero (mul_ne_zero hn hv) hq) ht'))
      (eq (Set.mem_univ t))
  have e := near.deriv_eq
  rw [h.one,deriv_const] at e
  exact one_ne_zero e

#print axioms raw_dense
end Q484.Height.SigmaPeriods
