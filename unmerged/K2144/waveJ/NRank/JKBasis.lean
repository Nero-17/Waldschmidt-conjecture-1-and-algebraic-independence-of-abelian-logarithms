import ArithmeticFromTiers

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth Q484.Readout NumberField Q484.Compression
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]

theorem pairedEmbeddingSum (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ ∈ reps, conjEmbedding σ ∉ reps)
    (f : (F →ₐ[ℚ] ℂ) → ℝ) :
    ∑ σ ∈ reps ∪ reps.image conjEmbedding, f σ =
      ∑ σ ∈ reps, (f σ + f (conjEmbedding σ)) := by
  have hd : Disjoint reps (reps.image conjEmbedding) := by
    refine Finset.disjoint_left.mpr ?_
    intro τ hτ ht
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp ht
    exact hsep σ hσ hτ
  have hi : Function.Injective (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
    intro σ τ h
    ext x
    have hx := DFunLike.congr_fun (show conjEmbedding σ = conjEmbedding τ from h) x
    change star (σ x) = star (τ x) at hx
    exact star_injective hx
  rw [Finset.sum_union hd, Finset.sum_image hi.injOn, Finset.sum_add_distrib]

theorem tierWeightOfPairedMass {V L : Type} (places : Finset V)
    (reps : V → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (radius η : ℝ)
    (mass : ∀ v ∈ places, ∀ i, radius ^ (-η) ≤
      ∑ _σ ∈ reps v i ∪ (reps v i).image conjEmbedding,
        (1 : ℝ) / (Module.finrank ℚ F : ℝ)) :
    ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ) := by
  intro v hv i
  have h := mass v hv i
  rw [pairedEmbeddingSum (reps v i) (hsep v hv i), Finset.sum_const,
    nsmul_eq_mul, ← add_div, ← mul_div_assoc] at h
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  apply (le_div_iff₀ hd).mp
  convert h using 1
  ring

end Q484.TraceNext


