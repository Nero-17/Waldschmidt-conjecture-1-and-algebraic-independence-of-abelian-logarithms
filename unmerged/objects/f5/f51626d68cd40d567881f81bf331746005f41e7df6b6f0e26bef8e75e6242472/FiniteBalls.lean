import Q484.Unnumbered.Projection

namespace Q484.Unnumbered
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem lattice_span_finrank :
    Module.finrank ℝ (Submodule.span ℝ (L : Set E)) = Module.finrank ℝ E := by
  rw [IsZLattice.span_top, finrank_top]

theorem lattice_finite_balls : Q484.Projection.FiniteBalls L := by
  intro R
  have hc : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discrete
  have hi := hc.isClosedEmbedding_subtypeVal
  have hf := (hi.isCompact_preimage (isCompact_closedBall (0 : E) R)).finite_of_discrete
  apply (hf.image Subtype.val).subset
  intro y hy
  exact ⟨⟨y,hy.1⟩, by simpa [Metric.mem_closedBall] using hy.2, rfl⟩

end Q484.Unnumbered
