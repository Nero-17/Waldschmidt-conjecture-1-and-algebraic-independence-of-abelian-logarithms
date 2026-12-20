import Q484.HeightFull.ChosenSignedPointFinite

namespace Q484.HeightFull
open NumberField
open scoped NumberField

theorem n7BaseFinite24 {F U I : Type} [Field F] [NumberField F]
    {d J : ℕ} (baseJet : U → I → (Fin d → ℕ) → F)
    (bad : FinitePlace F → Finset I) (f : FinitePlace F → ℝ)
    (den : FinitePlace F → I → F)
    (clear : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      IsIntegral ℤ (den l i * baseJet u i k))
    (positive : ∀ (l : FinitePlace F) i, i ∉ bad l → 0 < l (den l i))
    (price : ∀ (l : FinitePlace F) i, i ∉ bad l → 1 ≤ l (den l i) * f l) :
    ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (baseJet u i k) ≤ f l := by
  intro l u i hi k hk
  have bound (x : F) (hx : IsIntegral ℤ x) : l x ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F l.maximalIdeal (⟨x,hx⟩ : 𝓞 F)
  apply le_of_mul_le_mul_left _ (positive l i hi)
  rw [← map_mul]
  exact (bound _ (clear l u i hi k hk)).trans (price l i hi)

#print axioms n7BaseFinite24
end Q484.HeightFull
