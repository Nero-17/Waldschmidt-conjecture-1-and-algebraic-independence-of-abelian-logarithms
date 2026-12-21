import JSNRankBasis

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth Q484.Readout NumberField Q484.Compression
open scoped Classical NumberField

/-- Count all embeddings outside the chosen complex pairs, including real
embeddings, in the exceptional set. The choice may vary with the sample. -/
theorem tierWeightOfExceptionalCount {F : Type} [Field F] [NumberField F]
    {V L : Type} (places : Finset V)
    (r : V → L → Finset (F →ₐ[ℚ] ℂ))
    (sep : ∀ v ∈ places, ∀ i σ, σ ∈ r v i → conjEmbedding σ ∉ r v i)
    (radius η : ℝ)
    (bad : ∀ v ∈ places, ∀ i,
      ((Finset.univ \ (r v i ∪ (r v i).image conjEmbedding)).card : ℝ) ≤
        (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) -
          radius ^ (-η) * (Module.finrank ℚ F : ℝ)) :
    ∀ v ∈ places, ∀ i,
      radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((r v i).card : ℝ) := by
  apply tierWeightOfOrbitCard places r sep radius η
  intro v hv i
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  apply (le_div_iff₀ hd).mpr
  have h := bad v hv i
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (r v i ∪ (r v i).image conjEmbedding))
  rw [Finset.card_univ] at partition
  rw [← partition, Nat.cast_add] at h
  linarith only [h]

/-- Lines 1035–1050. Index the representatives by the level, the place,
and the sample at that place, independently of the precision exponent.
The exceptional count is a sufficient condition for the mass hypothesis. -/
theorem normalizedWeightPerSample {F : Type} [Field F] [NumberField F]
    {S V : Type} {L : S → V → Type} (places : S → Finset V)
    (r : ∀ s v, L s v → Finset (F →ₐ[ℚ] ℂ))
    (sep : ∀ s v, v ∈ places s → ∀ i σ, σ ∈ r s v i → conjEmbedding σ ∉ r s v i)
    (radius : S → ℝ) (η : ℝ)
    (bad : ∀ s v, v ∈ places s → ∀ i,
      ((Finset.univ \ (r s v i ∪ (r s v i).image conjEmbedding)).card : ℝ) ≤
        (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) -
          radius s ^ (-η) * (Module.finrank ℚ F : ℝ)) :
    ∀ s v, v ∈ places s → ∀ i,
      radius s ^ (-η) ≤ 2 * ((r s v i).card : ℝ) / (Module.finrank ℚ F : ℝ) := by
  intro s v hv i
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  apply (le_div_iff₀ hd).mpr
  exact tierWeightOfExceptionalCount ({()} : Finset Unit)
    (fun _ (_ : Unit) => r s v i)
    (fun _ _ _ => sep s v hv i) (radius s) η
    (fun _ _ _ => bad s v hv i) () (Finset.mem_singleton_self _) ()

end Q484.TraceNext
