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
  exact eq_bot_iff.mpr fun x _ => Submodule.mem_bot.mpr (Subsingleton.elim x 0)

#print axioms mordell_rank_pos_of_ne_bot
end Q484.Signed
