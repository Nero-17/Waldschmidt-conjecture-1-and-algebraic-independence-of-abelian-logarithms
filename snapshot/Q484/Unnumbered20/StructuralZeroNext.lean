import Q484.Rank.StructuralRank

namespace Q484.Rank

theorem structural_zero_next (k E ρ J : Type*) [Field k] [Field E] [Algebra k E]
    [Fintype ρ] [Fintype J] :
    structuralRank k (0 : Matrix ρ J E) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold structuralRank
  apply (matrixSpaceRank_le_iff k _ 0).mpr
  intro v hv
  have hz : v = 0 := by
    funext ij
    have h := hv (fun x => if x = ij then (1 : k) else 0) (by simp)
    simpa using h
  rw [hz]
  change (0 : Matrix ρ J k).rank ≤ 0
  simp

#print axioms structural_zero_next
end Q484.Rank
