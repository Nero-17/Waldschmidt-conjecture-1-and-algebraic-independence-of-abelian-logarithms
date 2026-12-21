import JZTreeCommon
import Mathlib.Analysis.Complex.Basic

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
open Filter Topology

theorem quotient_complex_period_two_point {k C : Type}
    [Field k] [Field C] [Algebra k C] (quotient : AbelianVariety k)
    [TopologicalSpace (quotient.pointsOver C)] [CompactSpace (quotient.pointsOver C)]
    (expMap : ℂ →+ quotient.pointsOver C) (hc : Continuous expMap)
    (ho : IsOpenMap expMap) (hs : Function.Surjective expMap)
    (hloc : ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn expMap U) :
    ∃ z : quotient.pointsOver C, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  apply compact_discrete_two_branch expMap hc ho hs
  obtain ⟨U, hU, hi⟩ := hloc
  filter_upwards [hU] with v hv
  intro hz
  exact hi hv (mem_of_mem_nhds hU) (hz.trans (map_zero expMap).symm)

end Q484.Curve
