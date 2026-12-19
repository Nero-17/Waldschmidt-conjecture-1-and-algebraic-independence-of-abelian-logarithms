import Q484.JointCrystal.Entry75Ordinary

namespace Q484.JointCrystal
open Q484.Crystal

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Infinite F]

theorem katz_matrix_degree {M : Matrix (Fin 2) (Fin 2) K} (gen : KatzOrbit F M)
    (t d : F) (ht : algebraMap F K t = M.trace) (hd : algebraMap F K d = M.det) :
    Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2))) = 2 := by
  let D := IntermediateField.adjoin F (Set.range (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2))
  have mem (i j : Fin 2) : M i j ∈ D :=
    IntermediateField.subset_adjoin F _ ⟨(i,j),rfl⟩
  change Algebra.trdeg F D = 2
  apply le_antisymm
  · let y : Fin 2 → D := fun i => ⟨M 1 i, mem 1 i⟩
    have he : (IntermediateField.adjoin F (Set.range y)).map D.val = D := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      let L := IntermediateField.adjoin F (Set.range (D.val ∘ y))
      have low (i : Fin 2) : M 1 i ∈ L :=
        IntermediateField.subset_adjoin F _ ⟨i,rfl⟩
      have top : M 0 0 ∈ L := by
        have eq : M 0 0 = algebraMap F K t - M 1 1 := by
          simp [ht, Matrix.trace, Fin.sum_univ_two]
        rw [eq]
        exact sub_mem (L.algebraMap_mem t) (low 1)
      have rhs : M 0 1 ∈ L := by
        have eq : M 0 1 = (M 0 0 * M 1 1 - algebraMap F K d) / M 1 0 := by
          rw [eq_div_iff (katz_lower gen), hd, Matrix.det_fin_two]
          ring
        rw [eq]
        exact div_mem (sub_mem (mul_mem top (low 1)) (L.algebraMap_mem d)) (low 0)
      apply le_antisymm
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨i,rfl⟩
        exact mem 1 i
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨⟨i,j⟩,rfl⟩
        change M i j ∈ L
        fin_cases i
        · fin_cases j
          · exact top
          · exact rhs
        · exact low j
    let _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range y)) D := by
      apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
      constructor
      intro a
      have ha : (a : K) ∈ (IntermediateField.adjoin F (Set.range y)).map D.val :=
        by rw [he]; exact a.property
      obtain ⟨b, hb, hba⟩ := ha
      have hba' : b = a := D.val.injective hba
      subst b
      exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin F (Set.range y))
    apply (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range y)).trans
    simpa using (Cardinal.mk_range_le : Cardinal.mk (Set.range y) ≤ Cardinal.mk (Fin 2))
  · let a : Fin 2 → F := ![0,1]
    let z : Fin 2 → D := fun i => ⟨(algebraMap F K (a i) - M 1 1) / M 1 0,
      div_mem (sub_mem (D.algebraMap_mem _) (mem 1 1)) (mem 1 0)⟩
    have hz : AlgebraicIndependent F z :=
      AlgebraicIndependent.of_comp (x := z) D.val (katz_independent gen a zero_ne_one)
    simpa using hz.lift_cardinalMk_le_trdeg

theorem ordinary_period_degree {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]
    [CharZero K] (dim : Module.finrank ℚ E = 2)
    (π : E) (ns : ∀ r : ℚ, algebraMap ℚ E r ≠ π)
    (ρ : E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (gen : KatzOrbit F (ρ π)) (t d : F)
    (ht : algebraMap F K t = (ρ π).trace) (hd : algebraMap F K d = (ρ π).det) :
    Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range (fun z : E × Fin 2 × Fin 2 => ρ z.1 z.2.1 z.2.2))) = 2 := by
  rw [ordinary_period_field F dim π ns ρ]
  exact katz_matrix_degree gen t d ht hd

end Q484.JointCrystal
