import JPGeoReductionLimit
import JQGeoReductionSpan

open Filter Topology Q484.Geometry
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
  [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
  {ι : Type} [Fintype ι] (a : ℕ → ι → valuationSubring p L)

theorem reductionDistance_generators_tendsto_iff_span :
    (∀ i, Tendsto (fun n => reductionDistance p L (a n i : L) (a n i).property)
      atTop (𝓝 0)) ↔
    ∀ (δ : ℝ) (hd : 0 < δ), ∀ᶠ n in atTop, ∀ b ∈ Ideal.span (Set.range (a n)),
      Ideal.Quotient.mk (Q484.Local.reductionIdeal (valuationSubring p L)
        (fun b => b.property) (local_norm p L).2.1 δ hd) b = 0 := by
  constructor
  · intro h δ hd
    apply (reduction_eventually_generators_iff_span p L δ hd a).mp
    intro i
    exact (reductionDistance_tendsto_zero_iff p L (fun n => a n i)).mp (h i) δ hd
  · intro h i
    apply (reductionDistance_tendsto_zero_iff p L (fun n => a n i)).mpr
    intro δ hd
    exact (reduction_eventually_generators_iff_span p L δ hd a).mpr (h δ hd) i

theorem reductionDistance_tendsto_of_eventually_mem_span
    (h : ∀ i, Tendsto (fun n => reductionDistance p L (a n i : L) (a n i).property)
      atTop (𝓝 0))
    (b : ℕ → valuationSubring p L)
    (hb : ∀ᶠ n in atTop, b n ∈ Ideal.span (Set.range (a n))) :
    Tendsto (fun n => reductionDistance p L (b n : L) (b n).property) atTop (𝓝 0) := by
  apply (reductionDistance_tendsto_zero_iff p L b).mpr
  intro δ hd
  filter_upwards [(reductionDistance_generators_tendsto_iff_span p L a).mp h δ hd,
    hb] with n hn hbn
  exact hn (b n) hbn

#print axioms reductionDistance_tendsto_of_eventually_mem_span
end Q484.Main
