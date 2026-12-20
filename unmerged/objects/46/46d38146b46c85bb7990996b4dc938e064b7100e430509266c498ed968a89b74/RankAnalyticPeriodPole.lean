import Mathlib

namespace Q484.Height
open Filter Topology

theorem rankAnalyticPeriodPole (L : PeriodPair) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), U z = L.weierstrassP z * z^2 := by
  have ha : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 :=
    (L.differentiableOn_weierstrassPExcept 0).analyticAt
      (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  refine ⟨fun z => z^2 * L.weierstrassPExcept 0 z + 1,
    ((analyticAt_id.pow 2).mul ha).add analyticAt_const, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  rw [mul_comm (L.weierstrassP z), ← L.weierstrassPExcept_add 0]
  simp [mul_add, hz]

#print axioms rankAnalyticPeriodPole
end Q484.Height
