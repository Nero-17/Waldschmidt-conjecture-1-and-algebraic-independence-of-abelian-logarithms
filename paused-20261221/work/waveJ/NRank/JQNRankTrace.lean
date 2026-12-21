import JPNRankTrace

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout
open scoped Classical NumberField

theorem embeddingMassPairs {F : Type} [Field F] [NumberField F]
    (r : Finset (F →ₐ[ℚ] ℂ))
    (sep : ∀ σ ∈ r, conjEmbedding σ ∉ r) :
    (∑ _σ ∈ r ∪ r.image (fun σ => conjEmbedding σ),
      (1 : ℝ) / (Module.finrank ℚ F : ℝ)) =
      ∑ _σ ∈ r, (2 : ℝ) / (Module.finrank ℚ F : ℝ) := by
  classical
  have inv : Function.Involutive (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
    intro σ
    apply AlgHom.ext
    intro x
    change star (star (σ x)) = σ x
    exact star_star _
  have dis : Disjoint r (r.image (fun σ => conjEmbedding σ)) := by
    apply Finset.disjoint_left.mpr
    intro σ h hi
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hi
    exact sep τ hτ h
  rw [Finset.sum_union dis, Finset.sum_image inv.injective.injOn,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem weightedTraceSamples {F : Type} [Field F] [NumberField F]
    {L : Type} (places : Finset (Ideal (𝓞 F))) (radius η : ℝ)
    (good : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (nonreal : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (closed : ∀ v ∈ places, ∀ i σ, σ ∈ good v i → conjEmbedding σ ∈ good v i)
    (mass : ∀ v ∈ places, ∀ i, radius ^ (-η) ≤
      ∑ _σ ∈ good v i, (1 : ℝ) / (Module.finrank ℚ F : ℝ)) :
    ∃ reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i) ∧
      (∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        2 * ((reps v i).card : ℝ)) ∧
      (∀ v ∈ places, ∀ i, radius ^ (-η) ≤
        ∑ _σ ∈ reps v i, (2 : ℝ) / (Module.finrank ℚ F : ℝ)) ∧
      ∀ (node : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop),
        (∀ v ∈ places, ∀ i σ, σ ∈ good v i → node v i σ) →
        ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → node v i σ := by
  classical
  obtain ⟨reps, sep, weight, sub, cover⟩ :=
    sampleTraceRepresentatives places radius η good nonreal closed (by
      intro v hv i
      simpa only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        using mass v hv i)
  refine ⟨reps, sep, weight, ?_, fun node hn v hv i σ hs =>
    hn v hv i σ (sub v hv i hs)⟩
  intro v hv i
  rw [← embeddingMassPairs (reps v i) (sep v hv i), cover v hv i]
  exact mass v hv i

end Q484.TraceNext
