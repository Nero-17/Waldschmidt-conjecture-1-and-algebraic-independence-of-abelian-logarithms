import JKNRankRank

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Readout
open Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth NumberField Q484.Compression
open scoped Classical NumberField

/-- The sample-wise good sets may vary. Covering them by the selected
conjugate pairs supplies the finite tier's weight and complement bounds. -/
theorem finiteTier_weight_of_good_cover {F L : Type} [Field F] [NumberField F]
    (places : Finset (Ideal (𝓞 F))) (radius η : ℝ)
    (good reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hgood : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      ((good v i).card : ℝ))
    (hcover : ∀ v ∈ places, ∀ i,
      good v i ⊆ reps v i ∪ (reps v i).image conjEmbedding) :
    (∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ)) ∧
    ∀ v ∈ places, ∀ i,
      ((Finset.univ \ (reps v i ∪ (reps v i).image conjEmbedding)).card : ℝ) +
        radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) := by
  suffices hw : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ) from
    ⟨hw, finiteTier_uncovered_bound places radius η reps hsep hw⟩
  intro v hv i
  refine (hgood v hv i).trans ?_
  have hc : (good v i).card ≤ (reps v i).card + (reps v i).card :=
    (Finset.card_le_card (hcover v hv i)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le))
  rw [two_mul]
  exact_mod_cast hc

end Q484.TraceNext
