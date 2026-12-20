import Q484.Crystal.Chart

namespace Q484.JointCrystal
variable {E K : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]
    [Field K] [CharZero K]

theorem ordinary_frobenius_span (dim : Module.finrank ℚ E = 2)
    (π : E) (ns : ∀ r : ℚ, algebraMap ℚ E r ≠ π) (x : E) :
    ∃ a b : ℚ, x = a • π + b • (1 : E) := by
  have hi : LinearIndependent ℚ ![π, (1 : E)] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
    intro r hr
    change r • (1 : E) = π at hr
    rw [Algebra.smul_def, mul_one] at hr
    exact ns r hr
  let basis := basisOfLinearIndependentOfCardEqFinrank hi (by simp [dim])
  refine ⟨basis.repr x 0, basis.repr x 1, ?_⟩
  have e := basis.sum_repr x
  rw [Fin.sum_univ_two] at e
  simpa [basis] using e.symm

theorem ordinary_period_field (F : Type) [Field F] [Algebra F K]
    (dim : Module.finrank ℚ E = 2)
    (π : E) (ns : ∀ r : ℚ, algebraMap ℚ E r ≠ π)
    (ρ : E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) :
    IntermediateField.adjoin F (Set.range (fun z : E × Fin 2 × Fin 2 => ρ z.1 z.2.1 z.2.2)) =
    IntermediateField.adjoin F (Set.range (fun ij : Fin 2 × Fin 2 => ρ π ij.1 ij.2)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨x,i,j⟩,rfl⟩
    change ρ x i j ∈ _
    obtain ⟨a,b,rfl⟩ := ordinary_frobenius_span dim π ns x
    rw [map_add, map_smul, map_smul, map_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, Algebra.smul_def,
      eq_ratCast, eq_ratCast, Matrix.one_apply]
    refine add_mem (mul_mem (SubfieldClass.ratCast_mem _ a)
      (IntermediateField.subset_adjoin F _ ⟨(i,j),rfl⟩))
      (mul_mem (SubfieldClass.ratCast_mem _ b) ?_)
    split
    · exact one_mem _
    · exact zero_mem _
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact IntermediateField.subset_adjoin F _ ⟨(π,i,j),rfl⟩

end Q484.JointCrystal
