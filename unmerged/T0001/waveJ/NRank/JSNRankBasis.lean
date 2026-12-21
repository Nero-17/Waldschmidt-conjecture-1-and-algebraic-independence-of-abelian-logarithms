import JKBasis
namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth Q484.Readout NumberField Q484.Compression
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
theorem pairedCardReal (r : Finset (F →ₐ[ℚ] ℂ)) (sep : ∀ σ ∈ r, conjEmbedding σ ∉ r) :
    ((r ∪ r.image conjEmbedding).card : ℝ) = 2 * (r.card : ℝ) := by
  have h := pairedEmbeddingSum r sep (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  ring
theorem tierWeightOfOrbitCard {V L : Type} (places : Finset V)
    (r : V → L → Finset (F →ₐ[ℚ] ℂ))
    (sep : ∀ v ∈ places, ∀ i σ, σ ∈ r v i → conjEmbedding σ ∉ r v i)
    (radius η : ℝ)
    (mass : ∀ v ∈ places, ∀ i, radius ^ (-η) ≤
      (((r v i ∪ (r v i).image conjEmbedding).card : ℝ) / (Module.finrank ℚ F : ℝ))) :
    ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((r v i).card : ℝ) := by
  intro v hv i
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [← pairedCardReal (r v i) (sep v hv i)]
  exact (le_div_iff₀ hd).mp (mass v hv i)
end Q484.TraceNext
