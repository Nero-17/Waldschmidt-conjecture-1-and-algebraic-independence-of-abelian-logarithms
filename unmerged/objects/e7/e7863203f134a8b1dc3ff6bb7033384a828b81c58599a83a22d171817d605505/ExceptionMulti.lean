import Mathlib

namespace Q484.ExceptionMulti

open IntermediateField

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

/-- The sign of each comparison can be absorbed into its algebraic matrix.
The affine chart is chosen so that the first coordinate of the line is nonzero. -/
theorem frame_field_le (u : ι → F) (t b : F) (z : K)
    (A : ι → Matrix (Fin 2) (Fin 2) K)
    (M : ι → Matrix (Fin 2) (Fin 2) F)
    (h : ∀ i j k, M i j k =
      (if j = 0 then u i else (u i)⁻¹) *
      (algebraMap K F (A i j 0) * (if k = 0 then t else b) +
       algebraMap K F (A i j 1) * (if k = 0 then algebraMap K F z * t
          else algebraMap K F z * b + t⁻¹))) :
    IntermediateField.adjoin K (Set.range fun p : ι × Fin 2 × Fin 2 =>
      M p.1 p.2.1 p.2.2) ≤
    IntermediateField.adjoin K (Set.range (Sum.elim u (fun j : Fin 2 =>
      if j = 0 then t else b))) := by
  let E := IntermediateField.adjoin K (Set.range (Sum.elim u (fun j : Fin 2 =>
      if j = 0 then t else b)))
  have hu (i : ι) : u i ∈ E :=
    IntermediateField.subset_adjoin K _ ⟨Sum.inl i, rfl⟩
  have ht : t ∈ E := IntermediateField.subset_adjoin K _ ⟨Sum.inr 0, by simp⟩
  have hb : b ∈ E := IntermediateField.subset_adjoin K _ ⟨Sum.inr 1, by simp⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i,j,k⟩, rfl⟩
  change M i j k ∈ E
  rw [h]
  apply E.mul_mem
  · split
    · exact hu i
    · exact E.inv_mem (hu i)
  apply E.add_mem
  · apply E.mul_mem (E.algebraMap_mem _)
    split
    · exact ht
    · exact hb
  · apply E.mul_mem (E.algebraMap_mem _)
    split
    · exact E.mul_mem (E.algebraMap_mem _) ht
    · exact E.add_mem (E.mul_mem (E.algebraMap_mem _) hb) (E.inv_mem ht)

#print axioms frame_field_le

end Q484.ExceptionMulti
