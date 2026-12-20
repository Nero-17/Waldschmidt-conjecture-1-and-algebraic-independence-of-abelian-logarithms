import Q484.Height.Heisenberg
import Q484.HeightGrid.Shear
import Q484.Signed.CMPointFree
namespace Q484.Height
open Q484.HeightGrid Q484.Signed

theorem rankArchNonempty {I : Type} [LinearOrder I] :
    Nonempty (MarkParam I (PairIndex I)) → Nonempty I := by
  rintro ⟨(⟨i,_⟩ | j) | i⟩
  · exact ⟨i⟩
  · exact ⟨j.val.1⟩
  · exact ⟨i⟩

theorem rankArchOrigin {I A : Type} [Nonempty I] [AddCommGroup A]
    (points : I → A) (ind : LinearIndependent ℤ points) :
    ∃ originPt : A, addOrderOf originPt = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨points i,?_⟩
  by_contra h
  exact cm_point_free ind i _ (Nat.pos_of_ne_zero h) (addOrderOf_nsmul_eq_zero _)

#print axioms rankArchNonempty
#print axioms rankArchOrigin
end Q484.Height
