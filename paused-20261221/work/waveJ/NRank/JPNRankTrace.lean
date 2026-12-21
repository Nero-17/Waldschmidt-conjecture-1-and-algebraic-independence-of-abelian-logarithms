import JNRankTrace
import Q484.TraceNext.Application

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout
open scoped Classical NumberField

/-- The sample-dependent family includes both embeddings of each good
complex place. Representatives are chosen before the precision parameter. -/
theorem sampleTraceRepresentatives {F : Type} [Field F] [NumberField F]
    {L : Type} (places : Finset (Ideal (𝓞 F))) (radius η : ℝ)
    (good : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (nonreal : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (closed : ∀ v ∈ places, ∀ i σ, σ ∈ good v i → conjEmbedding σ ∈ good v i)
    (mass : ∀ v ∈ places, ∀ i, radius ^ (-η) ≤
      ((good v i).card : ℝ) / (Module.finrank ℚ F : ℝ)) :
    ∃ reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i) ∧
      (∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        2 * ((reps v i).card : ℝ)) ∧
      (∀ v ∈ places, ∀ i, reps v i ⊆ good v i) ∧
      ∀ v ∈ places, ∀ i, reps v i ∪ (reps v i).image
        (fun σ => conjEmbedding σ) = good v i := by
  classical
  have inv : Function.Involutive (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
    intro σ
    apply AlgHom.ext
    intro x
    change star (star (σ x)) = σ x
    exact star_star _
  have pick : ∀ v : Ideal (𝓞 F), ∀ i : L, ∃ r : Finset (F →ₐ[ℚ] ℂ),
      v ∈ places → (∀ σ ∈ r, conjEmbedding σ ∉ r) ∧
        2 * r.card = (good v i).card ∧ r ⊆ good v i ∧
        r ∪ r.image (fun σ => conjEmbedding σ) = good v i := by
    intro v i
    by_cases hv : v ∈ places
    · obtain ⟨r, sep, mem, count, cover⟩ :=
        Q484.JNRankTrace.selectComplexPlaces _ inv (good v i) (closed v hv i)
          (fun σ _ => nonreal σ) (fun σ => σ ∈ good v i) (fun _ h => h)
          ∅ (by simp)
      exact ⟨r, fun _ => ⟨sep, count, fun σ h => (mem σ h).2.2, cover⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose reps hr using pick
  refine ⟨reps, fun v hv i => (hr v i hv).1, ?_,
    fun v hv i => (hr v i hv).2.2.1, fun v hv i => (hr v i hv).2.2.2⟩
  intro v hv i
  have pos : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  apply ((le_div_iff₀ pos).mp (mass v hv i)).trans
  exact_mod_cast (hr v i hv).2.1.symm.le

end Q484.TraceNext
