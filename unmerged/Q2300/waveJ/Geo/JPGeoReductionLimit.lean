import Q484.Main.Corpet
open Filter Topology Q484.Geometry
namespace Q484.Main
theorem reductionDistance_tendsto_zero_iff
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] (a : ℕ → valuationSubring p L) :
    Tendsto (fun n => reductionDistance p L (a n : L) (a n).property)
      atTop (𝓝 0) ↔
    ∀ (δ : ℝ) (hd : 0 < δ), ∀ᶠ n in atTop,
      Ideal.Quotient.mk (Q484.Local.reductionIdeal (valuationSubring p L)
        (fun b => b.property) (local_norm p L).2.1 δ hd) (a n) = 0 := by
  simp only [reductionDistance_eq]
  constructor
  · intro h δ hd
    filter_upwards [h.eventually (gt_mem_nhds hd)] with n hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [h δ hd] with n hn
    have small : ‖(a n : L)‖ < δ := Ideal.Quotient.eq_zero_iff_mem.mp hn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using small
#print axioms reductionDistance_tendsto_zero_iff
end Q484.Main
