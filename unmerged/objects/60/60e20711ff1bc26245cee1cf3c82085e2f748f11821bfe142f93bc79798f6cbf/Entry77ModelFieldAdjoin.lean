import Q484.Katz.Entry77ModelFieldExtra
namespace Q484.Katz

variable {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

theorem entry77ModelFieldAdjoin [IsAlgClosed L] {K : Type*} [Field K] [Algebra L K]
    (E₀ E : WeierstrassCurve L) (extra : Finset L) :
    ∃ F : IntermediateField ℚ L, FiniteDimensional ℚ F ∧ (∀ z ∈ extra, z ∈ F) ∧ (∃ imag : F, imag ^ 2 = -1) ∧
      ∃ W₀ W : WeierstrassCurve F,
        W₀.map (algebraMap F L) = E₀ ∧ W.map (algebraMap F L) = E ∧
        ∀ [alg : Algebra F K] [@IsScalarTower F L K
          (inferInstance : Algebra F L).toSMul (inferInstance : Algebra L K).toSMul alg.toSMul],
          W₀.map (algebraMap F K) = E₀.map (algebraMap L K) ∧
          W.map (algebraMap F K) = E.map (algebraMap L K) := by
  classical
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨F,dim,hx,rest⟩ := entry77ModelFieldTowerExtra (K:=K) E₀ E (insert i extra)
  refine ⟨F,dim,fun z hz => hx z (Finset.mem_insert_of_mem hz),
    ⟨⟨i,hx i (Finset.mem_insert_self _ _)⟩,?_⟩,rest⟩
  apply Subtype.ext
  exact hi

#print axioms entry77ModelFieldAdjoin
end Q484.Katz
