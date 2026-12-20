import Q484.SignedDirection.Lift

namespace Q484.Signed
open Module
open scoped TensorProduct

theorem mordell_rank_pos_of_ne_bot {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    {U : Submodule ℚ (ℚ ⊗[ℤ] G)} (hu : U ≠ ⊥) : 0 < finrank ℤ G := by
  rw [← mordell_finrank G]
  apply Module.finrank_pos_iff.mpr
  by_contra h
  letI := not_nontrivial_iff_subsingleton.mp h
  apply hu
  refine eq_bot_iff.mpr ?_
  intro x _
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

#print axioms mordell_rank_pos_of_ne_bot
end Q484.Signed
