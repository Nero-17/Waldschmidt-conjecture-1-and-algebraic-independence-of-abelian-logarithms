import Q484.Corpet25.Model

namespace Q484.Projection.ProjectiveChart

/-- A maximal coordinate gives an integral chart. Every coordinate which
is a unit there gives the same normalized coordinate norms. -/
theorem integral_chart_cover_of_coordinates
    {I L : Type} [Fintype I] [NormedField L] (x : I → L)
    (hx : ∃ i, x i ≠ 0) :
    ∃ j, x j ≠ 0 ∧ x j / x j = 1 ∧
      (∀ k, ‖x k / x j‖ ≤ 1) ∧
      ∀ i, ‖x i / x j‖ = 1 →
        x i ≠ 0 ∧ ∀ k, ‖x k / x i‖ = ‖x k / x j‖ := by
  classical
  obtain ⟨a, ha⟩ := hx
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖)
    ⟨a, Finset.mem_univ a⟩
  have hpos : 0 < ‖x j‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr ha) (hj a (Finset.mem_univ a))
  have hne : x j ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨j, hne, div_self hne, ?_, ?_⟩
  · intro k
    rw [norm_div, div_le_iff₀ hpos, one_mul]
    exact hj k (Finset.mem_univ k)
  · intro i hi
    rw [norm_div, div_eq_iff hpos.ne', one_mul] at hi
    refine ⟨norm_pos_iff.mp (hi.symm ▸ hpos : 0 < ‖x i‖), ?_⟩
    intro k
    rw [norm_div, norm_div, hi]

end Q484.Projection.ProjectiveChart
