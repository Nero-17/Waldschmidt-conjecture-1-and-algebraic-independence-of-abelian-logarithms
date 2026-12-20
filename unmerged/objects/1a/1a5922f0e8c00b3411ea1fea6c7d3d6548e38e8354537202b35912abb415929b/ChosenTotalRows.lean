import Mathlib
namespace Q484.HeightGrid
open Filter Topology
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
theorem chosenTotalRows (f : ℕ × ℕ → K) (hf : ∀ i, Summable (fun j => f (i,j)))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (h : ∀ i j, ‖f (i,j)‖ ≤ b i) :
    Summable f := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds hε))
  have hr (i : ℕ) : Set.Finite {j : ℕ | ¬ ‖f (i,j)‖ < ε} := by
    exact eventually_cofinite.mp
      ((tendsto_zero_iff_norm_tendsto_zero.mp (hf i).tendsto_cofinite_zero).eventually
        (gt_mem_nhds hε))
  apply eventually_cofinite.mpr
  refine ((Set.finite_Iio N).biUnion (fun i _ => (hr i).image (fun j => (i,j)))).subset ?_
  rintro ⟨i,j⟩ hij
  simp only [dist_zero_right,Real.norm_eq_abs,abs_norm] at hij
  have hi : i < N := by
    by_contra! hh
    exact hij ((h i j).trans_lt (hN i hh))
  exact Set.mem_iUnion₂.mpr ⟨i,hi,j,hij,rfl⟩
#print axioms chosenTotalRows
end Q484.HeightGrid
