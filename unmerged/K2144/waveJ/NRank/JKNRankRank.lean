import ArithmeticFromTiers

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Readout
open Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth NumberField Q484.Compression
open scoped Classical NumberField

/-- Count the embeddings left out by each finite-place sample, including
both members of every chosen conjugate pair in the covered set. -/
theorem finiteTier_uncovered_bound {F L : Type} [Field F] [NumberField F]
    (places : Finset (Ideal (𝓞 F))) (radius η : ℝ)
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ)) :
    ∀ v ∈ places, ∀ i,
      ((Finset.univ \ (reps v i ∪ (reps v i).image conjEmbedding)).card : ℝ) +
        radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) := by
  intro v hv i
  have hinj : Function.Injective (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
    intro σ τ h
    ext x
    have he := DFunLike.congr_fun (show conjEmbedding σ = conjEmbedding τ from h) x
    change star (σ x) = star (τ x) at he
    exact star_injective he
  have hd : Disjoint (reps v i) ((reps v i).image conjEmbedding) := by
    rw [Finset.disjoint_left]
    intro σ hσ hm
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hm
    exact hsep v hv i τ hτ hσ
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (reps v i ∪ (reps v i).image conjEmbedding))
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj,
    Finset.card_univ] at hc
  have hreal := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at hreal
  linarith [hweight v hv i]

end Q484.TraceNext
