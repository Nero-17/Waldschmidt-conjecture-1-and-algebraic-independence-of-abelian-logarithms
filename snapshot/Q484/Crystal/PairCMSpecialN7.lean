import Q484.Crystal.CM

namespace Q484.Crystal

theorem pairCMSpecialN7 {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) (d j : D)
    (coords : ∀ x : D, ∃ r s t u : ℚ, x = algebraMap ℚ D r + algebraMap ℚ D s * d +
      (algebraMap ℚ D t + algebraMap ℚ D u * d) * j)
    (z : k) (hz : z ≠ -z)
    (diag : A d = !![algebraMap k K z,0;0,-algebraMap k K z])
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q) :
    ∃ (M : Subring D) (a b c : K),
      (∀ x : D, x ∈ Subring.closure (insert j (M : Set D))) ∧
      (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
      a ≠ b ∧ A j * !![a,0;0,b] = !![b,0;0,a] * A j ∧
      c ∈ (⊥ : IntermediateField k K) ∧ c ≠ 0 ∧
      A (j*j) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  let F := (⊥ : IntermediateField k K).toSubfield
  let M := (cmMatrices F).comap A.toRingHom
  have hr (r : ℚ) : algebraMap ℚ K r ∈ F := by
    rw [IsScalarTower.algebraMap_apply ℚ k K]
    exact IntermediateField.algebraMap_mem _ _
  have rational (r : ℚ) : algebraMap ℚ D r ∈ M := by
    change A (algebraMap ℚ D r) ∈ cmMatrices F
    rw [A.commutes, Algebra.algebraMap_eq_smul_one]
    intro i l
    rw [Matrix.smul_apply, Algebra.smul_def]
    exact F.mul_mem (hr r) ((cmMatrices F).one_mem i l)
  have hd : d ∈ M := by
    change A d ∈ cmMatrices F
    rw [diag]
    have h : algebraMap k K z ∈ F := IntermediateField.algebraMap_mem _ _
    intro i l
    fin_cases i <;> fin_cases l
    · exact h
    · exact F.zero_mem
    · exact F.zero_mem
    · exact F.neg_mem h
  have incl : M ≤ Subring.closure (insert j (M : Set D)) :=
    fun _ hx => Subring.subset_closure (Set.mem_insert_of_mem _ hx)
  refine ⟨M,algebraMap k K z,-algebraMap k K z,algebraMap ℚ K q,?_,fun _ h => h,?_,?_,hr q,?_,?_⟩
  · intro x
    obtain ⟨r,s,t,u,rfl⟩ := coords x
    exact Subring.add_mem _ (incl (M.add_mem (rational r) (M.mul_mem (rational s) hd)))
      (Subring.mul_mem _ (incl (M.add_mem (rational t) (M.mul_mem (rational u) hd)))
        (Subring.subset_closure (Set.mem_insert _ _)))
  · rw [← map_neg]
    exact (algebraMap k K).injective.ne hz
  · have h := congrArg A anti
    rw [map_mul, map_mul, map_neg, diag] at h
    rw [h]
    congr 1
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  · exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hq
  · rw [sq,A.commutes,Algebra.algebraMap_eq_smul_one]
    ext i l
    rw [Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, smul_eq_mul]

#print axioms pairCMSpecialN7
end Q484.Crystal
