import Q484.Katz.Entry76Plain
import Q484.Katz.Line
import Q484.Crystal.KatzAssembly

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal

/- N27lines, ordered Frobenius lines at 7.6. At the line-coordinate step,
   discharge h with the N26 ideal for the transposed matrix in the original
   basis and supply a, sep, roots from the ordered characteristic roots.
   The geometric construction and the Katz-value identification stay upstream. -/
theorem n27OrderedLineField {F K : Type*} [Field F] [Field K] [CharZero F]
    [CharZero K] [Algebra F K] {M : Matrix (Fin 2) (Fin 2) K} {t d : F}
    (h : entry75PlainStatement F M.transpose t d)
    (a : Fin 2 → F) (sep : a 0 ≠ a 1)
    (roots : ∀ i, a i ^ 2 - t * a i + d = 0) :
    let c := fun i => (algebraMap F K (a i) - M 1 1) / M 1 0
    (∀ i, KatzEigen M (algebraMap F K (a i)) (c i)) ∧
    (∀ (i : Fin 2) (v : Fin 2 → K), v ≠ 0 →
      M.mulVec v = algebraMap F K (a i) • v → v 1 ≠ 0 ∧ v 0 / v 1 = c i) ∧
    IntermediateField.adjoin F (Set.range c) =
      IntermediateField.adjoin F (Set.range (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2)) ∧
    AlgebraicIndependent F c := by
  intro c
  obtain ⟨gen,ht,hd⟩ := entry76_plain_transpose h
  have eig (i : Fin 2) : KatzEigen M (algebraMap F K (a i)) (c i) := by
    apply katz_eigen_of_root gen
    rw [ht,hd]
    simpa only [map_add,map_sub,map_pow,map_mul,map_zero] using
      congrArg (algebraMap F K) (roots i)
  refine ⟨eig,?_,?_,katz_eigenlines gen a sep c eig⟩
  · intro i v hv he
    obtain ⟨hn,_,heq⟩ := katz_normalize gen hv he
    exact ⟨hn,heq⟩
  have hne : algebraMap F K (a 0) ≠ algebraMap F K (a 1) :=
    (algebraMap F K).injective.ne sep
  obtain ⟨_,_,_,_,m00,m01,m10,m11⟩ := katz_reconstruct (eig 0) (eig 1) hne
  let entries := fun ij : Fin 2 × Fin 2 => M ij.1 ij.2
  let B := IntermediateField.adjoin F (Set.range c)
  let D := IntermediateField.adjoin F (Set.range entries)
  have cm (i : Fin 2) : c i ∈ B :=
    IntermediateField.subset_adjoin F (Set.range c) (Set.mem_range_self i)
  have am (i : Fin 2) : algebraMap F K (a i) ∈ B := B.algebraMap_mem (a i)
  have mm (i j : Fin 2) : M i j ∈ D :=
    IntermediateField.subset_adjoin F (Set.range entries) (Set.mem_range_self (i,j))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact D.div_mem (D.sub_mem (D.algebraMap_mem (a i)) (mm 1 1)) (mm 1 0)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change M i j ∈ B
    have den := B.sub_mem (cm 0) (cm 1)
    fin_cases i <;> fin_cases j
    · change M 0 0 ∈ B
      rw [m00]
      exact B.div_mem (B.sub_mem (B.mul_mem (am 0) (cm 0)) (B.mul_mem (am 1) (cm 1))) den
    · change M 0 1 ∈ B
      rw [m01]
      exact B.div_mem (B.mul_mem (B.mul_mem (B.sub_mem (am 1) (am 0)) (cm 0)) (cm 1)) den
    · change M 1 0 ∈ B
      rw [m10]
      exact B.div_mem (B.sub_mem (am 0) (am 1)) den
    · change M 1 1 ∈ B
      rw [m11]
      exact B.div_mem (B.sub_mem (B.mul_mem (am 1) (cm 0)) (B.mul_mem (am 0) (cm 1))) den

#print axioms n27OrderedLineField
end Q484.Katz
