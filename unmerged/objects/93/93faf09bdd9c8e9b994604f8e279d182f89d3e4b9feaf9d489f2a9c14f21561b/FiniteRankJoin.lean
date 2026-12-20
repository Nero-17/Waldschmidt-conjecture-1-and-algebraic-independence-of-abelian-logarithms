import Q484.Curve.FiniteRank

namespace Q484.Curve
open Module MvPolynomial

theorem finiteRank_algebraic_vectors_across_fields
    {k K E σ ρ ι : Type*} [Field k] [Infinite k]
    [Field K] [Field E] [Algebra k K] [Algebra k E]
    [Fintype ρ] [Fintype ι]
    (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} {z : σ → E}
    (hx : AlgebraicIndependent k x) (hz : AlgebraicIndependent k z) :
    {v : ρ → k | (fun i => algebraMap k K (v i)) ∈ columnsAt M x} =
    {v : ρ → k | (fun i => algebraMap k E (v i)) ∈ columnsAt M z} := by
  have hr : (M.map (aeval x)).rank = (M.map (aeval z)).rank := by
    apply le_antisymm
    · exact (generic_rank_test M hx _).mpr ((generic_rank_test M hz _).mp le_rfl)
    · exact (generic_rank_test M hz _).mpr ((generic_rank_test M hx _).mp le_rfl)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at hr
  have hdim : finrank K (columnsAt M x) = finrank E (columnsAt M z) := hr
  ext v
  simp only [Set.mem_setOf_eq, algebraic_part_test M hx v, algebraic_part_test M hz v, hdim]

end Q484.Curve
