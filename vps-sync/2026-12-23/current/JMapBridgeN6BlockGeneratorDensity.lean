import Mathlib

namespace Q484.PackSeven

/- N6Kodaira, TeX 842–881. In n6MomentCellJet take gens to be the union G
   of the geometric core blocks and use the second conclusion for gen with
   the original ιU and denseU. Supply approx from the actual block construction.
   The growth bounds on these generators, the cell representatives reps and
   the sampled determinant det remain inputs at the original scales. -/
theorem n6BlockGeneratorDensity {E U κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (denseU : DenseRange ιU) (V : κ → Submodule ℝ E)
    (approx : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ i, ∃ v ∈ V i, ‖x - v‖ < ε) :
    let G := ⋃ i, (V i : Set E)
    Dense (ιU '' G) ∧ Dense (Submodule.span ℝ (ιU '' G) : Set U) := by
  intro G
  have hG : Dense G := by
    refine Metric.dense_iff.mpr ?_
    intro x ε hε
    obtain ⟨i,v,hv,hd⟩ := approx x ε hε
    refine ⟨v, ?_, Set.mem_iUnion.mpr ⟨i,hv⟩⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hd
  have hImage := denseU.dense_image ιU.continuous hG
  exact ⟨hImage, hImage.mono Submodule.subset_span⟩

#print axioms n6BlockGeneratorDensity
end Q484.PackSeven
