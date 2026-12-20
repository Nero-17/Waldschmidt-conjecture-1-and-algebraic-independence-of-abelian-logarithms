import Q484.Signed.CMFrobenius

namespace Q484.Signed

/-- One reference curve works even for an infinite family of representatives.
The generated field is unique because the family is nonempty. -/
theorem cm_family_common_field {F L I : Type*} [Field F] [Field L] [Algebra F L]
    [Nonempty I] (X : Matrix (Fin 2) (Fin 2) L)
    (Y : I → Matrix (Fin 2) (Fin 2) L)
    (pullback : ∀ i, ∃ A B : (Matrix (Fin 2) (Fin 2) F)ˣ,
      (algebraMap F L).mapMatrix A.val * X =
        Y i * (algebraMap F L).mapMatrix B.val)
    (degree : Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => X ij.1 ij.2)) ≤ 1) :
    ∃! E : IntermediateField F L,
      (∀ i, IntermediateField.adjoin F
        (Set.range fun ij : Fin 2 × Fin 2 => Y i ij.1 ij.2) = E) ∧
      Algebra.trdeg F (algebraicClosure E L) ≤ 1 := by
  have common : ∀ i, IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => Y i ij.1 ij.2) =
      IntermediateField.adjoin F (Set.range fun ij : Fin 2 × Fin 2 => X ij.1 ij.2) := by
    intro i
    obtain ⟨A, B, h⟩ := pullback i
    exact (cmCommon A B X (Y i) h).symm
  refine ⟨_, ⟨common, ?_⟩, ?_⟩
  · apply cm_closure_trdeg
    exact degree
  · intro E hE
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (hE.1 i).symm.trans (common i)

end Q484.Signed

#print axioms Q484.Signed.cm_family_common_field
