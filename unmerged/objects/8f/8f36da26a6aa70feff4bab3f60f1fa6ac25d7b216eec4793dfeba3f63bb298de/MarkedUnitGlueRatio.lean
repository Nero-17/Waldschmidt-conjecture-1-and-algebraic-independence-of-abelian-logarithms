import Q484.HeightFull.ChartSlopeDisc
namespace Q484.Height.MarkedUnit
open Filter Topology

theorem glueRatio (N D : ℂ → ℂ) (hd : Dense {z | D z ≠ 0})
    (loc : ∀ z, ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ ∀ᶠ w in 𝓝 z, N w = U w * D w) :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ ∀ z, N z = U z * D z := by
  choose u hu he using loc
  refine ⟨fun z => u z z, ?_, fun z => (he z).self_of_nhds⟩
  intro z
  apply (hu z).differentiableAt.congr_of_eventuallyEq
  filter_upwards [(hu z).eventually_analyticAt, (he z).eventually_nhds] with w hw ew
  change u w w = u z w
  by_contra h
  have ne := ((hu w).continuousAt.sub hw.continuousAt).eventually_ne (sub_ne_zero.mpr h)
  have ev : ∀ᶠ t in 𝓝 w, D t = 0 := by
    filter_upwards [he w,ew,ne] with t h1 h2 ht
    by_contra hn
    exact ht (sub_eq_zero.mpr (mul_right_cancel₀ hn (h1.symm.trans h2)))
  exact (mem_closure_iff_frequently.mp (hd w)) (ev.mono fun _ h0 hn => hn h0)

#print axioms glueRatio
end Q484.Height.MarkedUnit

