import Q484.Crystal.TracePeriodPair
namespace Q484.JointCrystal
open Filter Topology Q484.Crystal
open scoped PeriodPair

theorem entry75GermDerivative {F k : Type*} [Field F] [Field k] [Algebra F k]
    (L : PeriodPair) (val : k → ℂ → ℂ) (u : k →ₐ[F] k) (X Y : k) (c t z : ℂ)
    (htz : t*z ∉ L.lattice)
    (hx : ∀ x ∉ L.lattice, val X x = ℘[L] x - c)
    (hy : ∀ x ∉ L.lattice, val Y x = ℘'[L] x)
    (px : ∀ᶠ w in 𝓝[≠] z, val (u X) w = val X (t*w))
    (py : ∀ᶠ w in 𝓝[≠] z, val (u Y) w = val Y (t*w)) :
    ∀ᶠ w in 𝓝[≠] z, deriv (val (u X)) w = t * val (u Y) w := by
  have ht : ContinuousAt (fun w : ℂ => t*w) z := continuousAt_const.mul continuousAt_id
  have good : ∀ᶠ w in 𝓝[≠] z, t*w ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (ht.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds htz))
  have h : ∀ᶠ w in 𝓝[≠] z, val (u X) w = ℘[L] (t*w) - c := by
    filter_upwards [good,px] with w hw he
    exact he.trans (hx _ hw)
  filter_upwards [good,py,eventually_eventually_nhdsWithin.mpr h,self_mem_nhdsWithin]
    with w hw he hloc hn
  have hEq : val (u X) =ᶠ[𝓝 w] fun x => ℘[L] (t*x) - c := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hn)] at hloc
  have hm : HasDerivAt (fun x : ℂ => t*x) t w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul t
  have hh : HasDerivAt (fun x : ℂ => ℘[L] (t*x) - c) (℘'[L] (t*w) * t) w :=
    ((trace_period_dx L (t*w) hw).comp w hm).sub_const c
  rw [hEq.deriv_eq, hh.deriv, he, hy _ hw, mul_comm]

#print axioms entry75GermDerivative
end Q484.JointCrystal
