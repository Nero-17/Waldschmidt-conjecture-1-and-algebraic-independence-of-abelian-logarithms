import Q484.Criterion.ConjugatePlaces
namespace Q484.TraceFull
open NumberField Q484.Criterion
open scoped NumberField Classical

theorem pack1431_conjugate {F I : Type} [Field F] [NumberField F] [Fintype I]
    (good : (F →ₐ[ℚ] ℂ) → Prop) (B ε : ℝ) (x : I → F)
    (Y : (F →ₐ[ℚ] ℂ) → I → ℂ)
    (hweight : B ≤ ((Finset.univ.filter good).card : ℝ))
    (herr : ∀ σ, good σ → ∑ i, ‖σ (x i) - Y σ i‖ ^ 2 ≤ ε ^ 2) :
    let closedGood := fun σ => good σ ∨ good (conjEmbedding σ)
    (∀ σ, closedGood σ → closedGood (conjEmbedding σ)) ∧
    B ≤ ((Finset.univ.filter closedGood).card : ℝ) ∧
    ∃ Y' : (F →ₐ[ℚ] ℂ) → I → ℂ, (∀ σ, good σ → Y' σ = Y σ) ∧
      ∀ σ, closedGood σ → ∑ i, ‖σ (x i) - Y' σ i‖ ^ 2 ≤ ε ^ 2 := by
  intro closedGood
  refine ⟨?_, ?_, fun σ => if good σ then Y σ else fun i => star (Y (conjEmbedding σ) i), ?_, ?_⟩
  · intro σ h
    have inv : conjEmbedding (conjEmbedding σ) = σ := conjEmbedding_involutive F σ
    change good (conjEmbedding σ) ∨ good (conjEmbedding (conjEmbedding σ))
    rw [inv]
    exact Or.symm h
  · apply hweight.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro σ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp h).2⟩
  · intro σ h
    simp [h]
  · intro σ h
    by_cases hg : good σ
    · simpa [hg] using herr σ hg
    · have hc : good (conjEmbedding σ) := Or.resolve_left h hg
      apply le_trans _ (herr (conjEmbedding σ) hc)
      apply Finset.sum_le_sum
      intro i _
      simp only [hg, ite_false]
      have eq : σ (x i) - star (Y (conjEmbedding σ) i) =
          star (conjEmbedding σ (x i) - Y (conjEmbedding σ) i) := by
        simp [conjEmbedding_apply, star_sub]
      rw [eq, norm_star]
end Q484.TraceFull
