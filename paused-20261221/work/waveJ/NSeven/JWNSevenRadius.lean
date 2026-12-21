import Mathlib
open Filter Topology
namespace Q484.AddGauss
theorem n7_choose_multiple_radius (C R q : ℝ) (hC : 0 ≤ C) (hR : 0 < R) (hq : 0 < q) :
    ∃ r : ℝ, r = min (R / 2) (q / (C + 1)) ∧ 0 < r ∧ r < R ∧ C * r < q := by
  let r := min (R / 2) (q / (C + 1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hl : r ≤ R / 2 := min_le_left _ _
  have hu : r * (C + 1) ≤ q :=
    (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  exact ⟨r, rfl, hr, by linarith, by nlinarith⟩

theorem n7_joint_radius {V : Type*} [NormedAddCommGroup V]
    {U W : Set V} (hU : U ∈ 𝓝 (0 : V)) (hW : W ∈ 𝓝 (0 : V))
    (C D R q t : ℝ) (hC : 0 ≤ C) (hR : 0 < R) (hq : 0 < q) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ C * r < q ∧ D * r < t ∧
      Metric.closedBall (0 : V) r ⊆ U ∩ W := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hW)
  obtain ⟨r, _, hr, hlt, hsmall⟩ := n7_choose_multiple_radius
    (max C D) (min R δ) (min q t) (hC.trans (le_max_left _ _))
    (lt_min hR hδ) (lt_min hq ht)
  refine ⟨r, hr, hlt.trans_le (min_le_left _ _), ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left C D) hr.le).trans_lt
      (hsmall.trans_le (min_le_left _ _))
  · exact (mul_le_mul_of_nonneg_right (le_max_right C D) hr.le).trans_lt
      (hsmall.trans_le (min_le_right _ _))
  · exact (Metric.closedBall_subset_ball (hlt.trans_le (min_le_right _ _))).trans hsub
end Q484.AddGauss