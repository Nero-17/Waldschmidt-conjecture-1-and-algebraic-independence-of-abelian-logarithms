import Q484.Crystal.TracePeriodPair

namespace Q484.Height
open Filter
open scoped Topology PeriodPair

theorem rankPeriodPunctured (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hn hz
  exact fun hm => hz ⟨hm, hn⟩

theorem rankAnalyticPeriodEquation (W : WeierstrassCurve.Affine ℤ) (L : PeriodPair)
    (h2 : L.g₂ = (W.c₄ : ℂ)/12) (h3 : L.g₃ = (W.c₆ : ℂ)/216) :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘'[L] z ^ 2 = 4 * ℘[L] z ^ 3 -
      (W.c₄ : ℂ)/12 * ℘[L] z - (W.c₆ : ℂ)/216) ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasDerivAt ℘[L] (℘'[L] z) z := by
  constructor
  · filter_upwards [rankPeriodPunctured L] with z hz
    rw [L.derivWeierstrassP_sq z hz, h2, h3]
  · exact (rankPeriodPunctured L).mono (Q484.Crystal.trace_period_dx L)

#print axioms rankAnalyticPeriodEquation
end Q484.Height
