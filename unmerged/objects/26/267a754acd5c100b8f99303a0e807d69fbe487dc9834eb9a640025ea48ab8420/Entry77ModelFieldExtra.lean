import Mathlib

namespace Q484.Katz

variable {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

theorem entry77ModelFieldExtra (E₀ E : WeierstrassCurve L) (extra : Finset L) :
    ∃ F : IntermediateField ℚ L, FiniteDimensional ℚ F ∧ (∀ z ∈ extra, z ∈ F) ∧
      ∃ W₀ W : WeierstrassCurve F,
        W₀.map (algebraMap F L) = E₀ ∧ W.map (algebraMap F L) = E := by
  classical
  let s : Finset L := {E₀.a₁, E₀.a₂, E₀.a₃, E₀.a₄, E₀.a₆, E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} ∪ extra
  let F := IntermediateField.adjoin ℚ (s : Set L)
  have dim : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).isIntegral
  have mem (z : L) (hz : z ∈ s) : z ∈ F := IntermediateField.subset_adjoin ℚ _ hz
  exact ⟨F, dim, fun z hz => mem z (Finset.mem_union_right _ hz), ⟨⟨E₀.a₁, mem _ (by simp [s])⟩,
    ⟨E₀.a₂, mem _ (by simp [s])⟩,
    ⟨E₀.a₃, mem _ (by simp [s])⟩,
    ⟨E₀.a₄, mem _ (by simp [s])⟩,
    ⟨E₀.a₆, mem _ (by simp [s])⟩⟩,
    ⟨⟨E.a₁, mem _ (by simp [s])⟩,
    ⟨E.a₂, mem _ (by simp [s])⟩,
    ⟨E.a₃, mem _ (by simp [s])⟩,
    ⟨E.a₄, mem _ (by simp [s])⟩,
    ⟨E.a₆, mem _ (by simp [s])⟩⟩, rfl, rfl⟩

private theorem mapTowerExtra77 {F L K : Type*} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]
    (W : WeierstrassCurve F) :
    W.map (algebraMap F K) = (W.map (algebraMap F L)).map (algebraMap L K) := by
  rw [IsScalarTower.algebraMap_eq F L K]
  rfl

theorem entry77ModelFieldTowerExtra {K : Type*} [Field K] [Algebra L K]
    (E₀ E : WeierstrassCurve L) (extra : Finset L) :
    ∃ F : IntermediateField ℚ L, FiniteDimensional ℚ F ∧ (∀ z ∈ extra, z ∈ F) ∧
      ∃ W₀ W : WeierstrassCurve F,
        W₀.map (algebraMap F L) = E₀ ∧ W.map (algebraMap F L) = E ∧
        ∀ [alg : Algebra F K] [@IsScalarTower F L K
          (inferInstance : Algebra F L).toSMul (inferInstance : Algebra L K).toSMul alg.toSMul],
          W₀.map (algebraMap F K) = E₀.map (algebraMap L K) ∧
          W.map (algebraMap F K) = E.map (algebraMap L K) := by
  obtain ⟨F, dim, hx, W₀, W, rfl, rfl⟩ := entry77ModelFieldExtra E₀ E extra
  refine ⟨F, dim, hx, W₀, W, rfl, rfl, ?_⟩
  intro alg tower
  exact ⟨@mapTowerExtra77 F L K _ _ _ _ _ alg tower W₀,
    @mapTowerExtra77 F L K _ _ _ _ _ alg tower W⟩

#print axioms entry77ModelFieldExtra
#print axioms entry77ModelFieldTowerExtra
end Q484.Katz

