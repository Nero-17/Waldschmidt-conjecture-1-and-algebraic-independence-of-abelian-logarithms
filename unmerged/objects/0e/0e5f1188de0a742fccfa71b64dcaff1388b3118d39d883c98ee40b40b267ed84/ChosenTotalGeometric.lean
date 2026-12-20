import Mathlib
namespace Q484.HeightGrid
open Finset.HasAntidiagonal Filter Topology
open scoped Classical
variable {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1500000

theorem chosenTotalGeometric (f : ℕ → ℕ → K) {r B : ℝ}
    (hs : ∀ i, Summable (f i)) (hb : ∀ i j, ‖f i j‖ ≤ r^i*B)
    (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun p : ℕ × ℕ => f p.1 p.2) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have lim : Tendsto (fun i : ℕ => r^i*B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const B
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds he))
  have hrow (i : ℕ) : ∃ n, ∀ j ≥ n, ‖f i j‖ < ε :=
    eventually_atTop.1 ((tendsto_zero_iff_norm_tendsto_zero.mp (hs i).tendsto_atTop_zero).eventually
      (gt_mem_nhds he))
  choose n hn using hrow
  apply eventually_cofinite.mpr
  refine ((Set.finite_Iio N).prod (Set.finite_Iio ((Finset.range N).sup n))).subset ?_
  rintro ⟨i,j⟩ h
  simp only [Real.dist_eq,sub_zero,abs_norm] at h
  have hi : i < N := lt_of_not_ge fun hh => h ((hb i j).trans_lt (hN i hh))
  refine ⟨hi,lt_of_not_ge fun hh => h (hn i j ?_)⟩
  exact le_trans (Finset.le_sup (f := n) (Finset.mem_range.mpr hi)) hh
#print axioms chosenTotalGeometric
end Q484.HeightGrid
