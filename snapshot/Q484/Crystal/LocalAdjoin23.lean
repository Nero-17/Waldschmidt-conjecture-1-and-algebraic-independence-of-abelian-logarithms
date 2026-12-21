import Q484.Crystal.ExceptionNeroSquareField

namespace Q484.Crystal.NeroFirstCopy

theorem localAdjoin23 {F K : Type} [Field F] [NumberField F] [NormedField K]
    (σ : F →+* K) (w : F) (π : K) (hπ : π ^ 2 = σ ((-w - 1) / 2) - 1) :
    letI : Algebra F K := σ.toAlgebra
    let L := IntermediateField.adjoin F ({π} : Set K)
    NumberField L ∧ (∀ x : F, L.val (algebraMap F L x) = σ x) ∧
      ∃ y : L, L.val y = π := by
  letI : Algebra F K := σ.toAlgebra
  let L := IntermediateField.adjoin F ({π} : Set K)
  have hi : IsIntegral F π := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (((-w - 1) / 2) - 1), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub, map_one]
      exact sub_eq_zero.mpr hπ
  letI : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hi
  exact ⟨NumberField.of_module_finite F L, fun x => L.val.commutes x,
    ⟨π, IntermediateField.subset_adjoin F ({π} : Set K) (Set.mem_singleton π)⟩, rfl⟩

#print axioms localAdjoin23
end Q484.Crystal.NeroFirstCopy
