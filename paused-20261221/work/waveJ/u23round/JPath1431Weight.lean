import Q484.Criterion.ConjugatePlaces
namespace Q484.TraceFull
open Q484.Criterion NumberField
open scoped Classical NumberField
theorem path1431_weight {F : Type} [Field F] [NumberField F]
    (s : Finset (F →ₐ[ℚ] ℂ)) (hdisj : Disjoint s (s.image conjEmbedding))
    (R C : ℝ) (hweight : R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * (s.card : ℝ)) :
    let closedGood := s ∪ s.image conjEmbedding
    (∀ σ : F →ₐ[ℚ] ℂ, σ ∈ closedGood → conjEmbedding σ ∈ closedGood) ∧
    R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
      ((Finset.univ.filter (fun σ => σ ∈ closedGood)).card : ℝ) := by
  intro closedGood
  have hinv := conjEmbedding_involutive F
  constructor
  · intro σ hσ
    rcases Finset.mem_union.mp hσ with hs | hs
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨σ, hs, rfl⟩))
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hs
      rw [show conjEmbedding (conjEmbedding τ) = τ from hinv τ]
      exact Finset.mem_union.mpr (Or.inl hτ)
  · have hcard : closedGood.card = 2 * s.card := by
      change (s ∪ s.image conjEmbedding).card = 2 * s.card
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinv.injective, two_mul]
    have hfilter : (Finset.univ.filter (fun σ => σ ∈ closedGood)) = closedGood := by
      ext σ
      simp
    rw [hfilter, hcard, Nat.cast_mul, Nat.cast_ofNat]
    exact hweight
end Q484.TraceFull
