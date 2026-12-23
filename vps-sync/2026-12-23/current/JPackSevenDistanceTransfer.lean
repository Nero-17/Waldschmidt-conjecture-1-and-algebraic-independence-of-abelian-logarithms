import JPackSevenDoubleCompare
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart Filter Topology
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem n7_dm_tendsto_of_scaled_le
    {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, c * f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun n => g n / c) atTop (𝓝 0) := by simpa using hg.div_const c
  have hupper (n : ℕ) : f n ≤ g n / c := by
    rw [le_div_iff₀ hc,mul_comm]
    exact hfg n
  exact squeeze_zero hf hupper ht

theorem n7_dm_tendsto_iff {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) (π : n7_integer_ring M)
    {I : Type} [Fintype I] (hirr : Irreducible π)
    [IsDedekindDomain (n7_integer_ring M)]
    {K : Type} [Field K] (S T : Set (I → valuationSubring p L)) (i : I)
    (y : ℕ → (Spec (.of L) ⟶ space I K)) (j r : ℕ → I)
    (hj : ∀ n, inChart (y n) (j n)) (hr : ∀ n, inChart (y n) (r n))
    (a b : ℕ → I → valuationSubring p L)
    (ha : ∀ n, a n ∈ S) (hb : ∀ n, b n ∈ T)
    (haj : ∀ n t, (a n t : L) = affineCoord (y n) (j n) (hj n) t)
    (hbr : ∀ n t, (b n t : L) = affineCoord (y n) (r n) (hr n) t) :
    Tendsto (fun n => n7_dm_dist M π S i (a n) (ha n)) atTop (𝓝 0) ↔
      Tendsto (fun n => n7_dm_dist M π T i (b n) (hb n)) atTop (𝓝 0) := by
  obtain ⟨N₁,N₂,hcompare⟩ := n7_dm_compare M π hirr (K := K) S T i
  obtain ⟨_,hS⟩ := n7_chart_point_uniform_distance M π hirr S i
  obtain ⟨_,hT⟩ := n7_chart_point_uniform_distance M π hirr T i
  have hπ : 0 < ‖(n7_integer_map M π : L)‖ := norm_pos_iff.mpr (n7_integer_small M π hirr).1
  have hpair := fun n => hcompare (y n) (j n) (r n) (hj n) (hr n)
      (a n) (b n) (ha n) (hb n) (haj n) (hbr n)
  constructor
  · intro hlim
    exact n7_dm_tendsto_of_scaled_le (pow_pos hπ N₂)
      (fun n => (norm_nonneg _).trans (hT (b n) (hb n)).1) (fun n => (hpair n).2) hlim
  · intro hlim
    exact n7_dm_tendsto_of_scaled_le (pow_pos hπ N₁)
      (fun n => (norm_nonneg _).trans (hS (a n) (ha n)).1) (fun n => (hpair n).1) hlim

end Q484.PackSeven
