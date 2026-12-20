import Q484.CrystalFull.JetLabel

namespace Q484.CrystalFull
open Q484.Height
noncomputable section

variable {N : ℕ} {A D I V σ K : Type} [AddCommGroup A] [AddCommGroup D]
    [CommRing K] {F : V → Type} [∀ v, AddCommGroup (F v)]
    {L : V → Type} [∀ v, CommRing (L v)]
    (red₀ : ∀ v, killedBy N D ≃+ killedBy N (F v))
    (red : ∀ v, killedBy N A ≃+ killedBy N (F v))
    (offZero : Set I) (ι : ∀ v, K →+* L v)
    (P : JetGrid N D offZero → MvPolynomial σ K)

/-- Extract the coefficients once in the central field. Each receiver can use
its own coefficient embedding and its own two reduction isomorphisms. -/
theorem jetLabel_common_coeff :
    ∃ c : JetGrid N D offZero → (σ →₀ ℕ) → K, ∀ v x d,
      
        (MvPolynomial.map (ι v) (P (jetLabelGrid (red₀ v) (red v) offZero x))).coeff d =
      ι v (c (jetLabelGrid (red₀ v) (red v) offZero x) d) ∧
      ∀ i, red₀ v ((jetLabelGrid (red₀ v) (red v) offZero x).val i) = red v (x.val i) := by
  refine ⟨fun y d => (P y).coeff d, ?_⟩
  intro v x d
  exact ⟨by rw [MvPolynomial.coeff_map], fun i => jetLabel_spec (red₀ v) (red v) (x.val i)⟩

end
end Q484.CrystalFull

