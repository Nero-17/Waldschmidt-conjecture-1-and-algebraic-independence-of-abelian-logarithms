import Q484.Crystal.DefectConjugate

namespace Q484.Crystal

theorem exceptionMapN6 (k : Type) [Field k] {K α ι D : Type} [Field K]
    [Algebra k K] [AddCommGroup D] [Module ℚ D] [CharZero K]
    (M : α → ι → Matrix (Fin 2) (Fin 2) K)
    (ρ : α → D →ₗ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (basis : ι → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (realize : ∀ x i, M x i = ρ x (basis i)) (x : α) :
    IntermediateField.adjoin k (endoEntries (fun y d => ρ y d) x) =
      IntermediateField.adjoin k (endoEntries M x) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨d, i, j⟩, rfl⟩
    let L := IntermediateField.adjoin k (endoEntries M x)
    change ρ x d i j ∈ L
    have hd : d ∈ Submodule.span ℚ (Set.range basis) := by rw [span]; trivial
    induction hd using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, rfl⟩ := hz
      rw [← realize]
      exact IntermediateField.subset_adjoin k _ ⟨(u, i, j), rfl⟩
    | zero => rw [map_zero]; exact L.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact L.add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul, Matrix.smul_apply, Rat.smul_def]
      apply L.mul_mem _ ha
      rw [← Rat.num_div_den c, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      exact L.div_mem (L.intCast_mem _) (L.natCast_mem _)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨u, i, j⟩, rfl⟩
    change M x u i j ∈ _
    rw [realize]
    exact IntermediateField.subset_adjoin k _ ⟨(basis u, i, j), rfl⟩

#print axioms exceptionMapN6
end Q484.Crystal

