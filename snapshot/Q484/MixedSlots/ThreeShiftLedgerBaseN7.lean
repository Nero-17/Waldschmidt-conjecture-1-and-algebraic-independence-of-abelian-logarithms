import Q484.MixedSlots.ThreeShiftLedgerReadN7

namespace Q484.MixedSlots

theorem threeShiftLedgerBaseN7 {K M ι : Type} [Field K] [Field M] [Algebra K M]
    (E : ι → WeierstrassCurve K) (B : ι → Fin 3 → K) :
    (∀ (γ : M ≃ₐ[K] M) i,
      γ ((E i).baseChange M).a₁ = ((E i).baseChange M).a₁ ∧
      γ ((E i).baseChange M).a₃ = ((E i).baseChange M).a₃ ∧
      γ ((E i).baseChange M).b₂ = ((E i).baseChange M).b₂) ∧
    (∀ (γ : M ≃ₐ[K] M) i j, γ (algebraMap K M (B i j)) = algebraMap K M (B i j)) := by
  constructor
  · intro γ i
    have h₁ : γ ((E i).baseChange M).a₁ = ((E i).baseChange M).a₁ :=
      γ.commutes (E i).a₁
    have h₂ : γ ((E i).baseChange M).a₂ = ((E i).baseChange M).a₂ :=
      γ.commutes (E i).a₂
    refine ⟨h₁, γ.commutes (E i).a₃, ?_⟩
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat, h₁, h₂]
  · exact fun γ i j => γ.commutes (B i j)

#print axioms threeShiftLedgerBaseN7
end Q484.MixedSlots
