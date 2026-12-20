import Mathlib

namespace Q484.Katz

variable {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

theorem entry77ModelField (E₀ E : WeierstrassCurve L) :
    ∃ F : IntermediateField ℚ L, FiniteDimensional ℚ F ∧
      ∃ W₀ W : WeierstrassCurve F,
        W₀.map (algebraMap F L) = E₀ ∧ W.map (algebraMap F L) = E := by
  classical
  let s : Finset L := {E₀.a₁, E₀.a₂, E₀.a₃, E₀.a₄, E₀.a₆, E.a₁, E.a₂, E.a₃, E.a₄, E.a₆}
  let F := IntermediateField.adjoin ℚ (s : Set L)
  have dim : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).isIntegral
  have mem (z : L) (hz : z ∈ s) : z ∈ F := IntermediateField.subset_adjoin ℚ _ hz
  exact ⟨F, dim, ⟨⟨E₀.a₁, mem _ (by simp [s])⟩,
    ⟨E₀.a₂, mem _ (by simp [s])⟩,
    ⟨E₀.a₃, mem _ (by simp [s])⟩,
    ⟨E₀.a₄, mem _ (by simp [s])⟩,
    ⟨E₀.a₆, mem _ (by simp [s])⟩⟩,
    ⟨⟨E.a₁, mem _ (by simp [s])⟩,
    ⟨E.a₂, mem _ (by simp [s])⟩,
    ⟨E.a₃, mem _ (by simp [s])⟩,
    ⟨E.a₄, mem _ (by simp [s])⟩,
    ⟨E.a₆, mem _ (by simp [s])⟩⟩, rfl, rfl⟩

private theorem mapTower77 {F L K : Type*} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]
    (W : WeierstrassCurve F) :
    W.map (algebraMap F K) = (W.map (algebraMap F L)).map (algebraMap L K) := by
  rw [IsScalarTower.algebraMap_eq F L K]
  rfl

theorem entry77ModelFieldTower {K : Type*} [Field K] [Algebra L K]
    (E₀ E : WeierstrassCurve L) :
    ∃ F : IntermediateField ℚ L, FiniteDimensional ℚ F ∧
      ∃ W₀ W : WeierstrassCurve F,
        W₀.map (algebraMap F L) = E₀ ∧ W.map (algebraMap F L) = E ∧
        ∀ [alg : Algebra F K] [@IsScalarTower F L K
          (inferInstanceAs (Algebra F L)).toSMul (inferInstanceAs (Algebra L K)).toSMul alg.toSMul],
          W₀.map (algebraMap F K) = E₀.map (algebraMap L K) ∧
          W.map (algebraMap F K) = E.map (algebraMap L K) := by
  obtain ⟨F, dim, W₀, W, rfl, rfl⟩ := entry77ModelField E₀ E
  refine ⟨F, dim, W₀, W, rfl, rfl, ?_⟩
  intro alg tower
  exact ⟨@mapTower77 F L K _ _ _ _ _ alg tower W₀,
    @mapTower77 F L K _ _ _ _ _ alg tower W⟩

#print axioms entry77ModelField
#print axioms entry77ModelFieldTower
end Q484.Katz
