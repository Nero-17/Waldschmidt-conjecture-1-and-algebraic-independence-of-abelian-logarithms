import Q484.Main.TupleRanks
namespace Q484.Rank
open scoped Classical
theorem actual38_conjugate_bound {K J : Type} [Field K] [CharZero K] [Fintype J]
    {n : ℕ} (V : Submodule K (Fin n × J → K)) :
    matrixSpaceRank K V ≤ matrixSpaceRank K (conjugateSpan V) := by
  apply (matrixSpaceRank_le_iff K V _).2
  intro x hx
  apply (matrixSpaceRank_le_iff K (conjugateSpan V) _).1 le_rfl x
  unfold conjugateSpan
  exact Submodule.subset_span ⟨1,x,hx,rfl⟩
end Q484.Rank
