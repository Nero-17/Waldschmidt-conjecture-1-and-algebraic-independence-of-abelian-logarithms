import JLNRankRank
import JNRankTrace

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Readout
open Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth NumberField Q484.Compression
open scoped Classical NumberField

theorem finiteTier_select_good_pairs {F L : Type} [Field F] [NumberField F]
    (places : Finset (Ideal (𝓞 F))) (radius η : ℝ)
    (good : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (stable : ∀ v ∈ places, ∀ i σ, σ ∈ good v i → conjEmbedding σ ∈ good v i)
    (nonreal : ∀ v ∈ places, ∀ i σ, σ ∈ good v i → conjEmbedding σ ≠ σ)
    (hgood : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      ((good v i).card : ℝ)) :
    ∃ reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i) ∧
      (∀ v ∈ places, ∀ i, reps v i ∪ (reps v i).image conjEmbedding = good v i) ∧
      (∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        2 * ((reps v i).card : ℝ)) ∧
      ∀ v ∈ places, ∀ i,
        ((Finset.univ \ (reps v i ∪ (reps v i).image conjEmbedding)).card : ℝ) +
          radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
          (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) := by
  classical
  have inv : Function.Involutive (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
    intro σ
    apply AlgHom.ext
    intro x
    change star (star (σ x)) = σ x
    exact star_star _
  have pick (v : Ideal (𝓞 F)) (i : L) :
      ∃ s : Finset (F →ₐ[ℚ] ℂ), v ∈ places →
        (∀ σ ∈ s, conjEmbedding σ ∉ s) ∧ s ∪ s.image conjEmbedding = good v i := by
    by_cases hv : v ∈ places
    · obtain ⟨s, sep, _, _, cover⟩ :=
        Q484.JNRankTrace.selectComplexPlaces _ inv (good v i) (stable v hv i)
          (nonreal v hv i) (fun σ => σ ∈ good v i) (fun _ h => h) ∅ (by simp)
      exact ⟨s, fun _ => ⟨sep, cover⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose reps hr using pick
  have sep := fun v hv i => (hr v i hv).1
  have cover := fun v hv i => (hr v i hv).2
  exact ⟨reps, sep, cover, finiteTier_weight_of_good_cover places radius η good reps
    sep hgood (fun v hv i => (cover v hv i).symm.subset)⟩

end Q484.TraceNext
