import JNRankTrace
import Q484.TraceNext.Application

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout
open scoped Classical NumberField

/-- Remove the entire distinguished archimedean place before choosing
the embedding representatives for the complex trace obstruction. -/
theorem separateTraceEmbeddings {F : Type} [Field F] [NumberField F]
    (σ₀ : F →ₐ[ℚ] ℂ) (nonreal : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (good : (F →ₐ[ℚ] ℂ) → Prop)
    (stable : ∀ σ, good σ → good (conjEmbedding σ)) :
    ∃ reps : Finset (F →ₐ[ℚ] ℂ),
      (∀ σ ∈ reps, conjEmbedding σ ∉ reps) ∧
      σ₀ ∉ reps ∧ conjEmbedding σ₀ ∉ reps ∧
      (∀ σ ∈ reps, good σ) ∧
      ∀ σ, (σ ∈ reps ∨ conjEmbedding σ ∈ reps) ↔
        good σ ∧ σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
  classical
  have inv : Function.Involutive (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
    intro σ
    apply AlgHom.ext
    intro x
    change star (star (σ x)) = σ x
    exact star_star _
  let places := Finset.univ.filter (fun σ : F →ₐ[ℚ] ℂ =>
    good σ ∧ σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀)
  have mem (σ) : σ ∈ places ↔ good σ ∧ σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
    simp only [places, Finset.mem_filter, Finset.mem_univ, true_and]
  have closed : ∀ σ ∈ places, conjEmbedding σ ∈ places := by
    intro σ h
    obtain ⟨hg, h₀, hc⟩ := (mem σ).mp h
    refine (mem _).mpr ⟨stable σ hg, ?_, ?_⟩
    · intro heq
      exact hc ((inv σ).symm.trans (congrArg (fun τ => conjEmbedding τ) heq))
    · exact fun h' => h₀ (inv.injective h')
  obtain ⟨reps, sep, valid, _, cover⟩ :=
    Q484.JNRankTrace.selectComplexPlaces _ inv places closed
      (fun σ _ => nonreal σ) good (fun σ h => ((mem σ).mp h).1)
      ∅ (by simp)
  have sub : reps ⊆ places := by
    intro σ h
    rw [← cover]
    exact Finset.mem_union_left _ h
  refine ⟨reps, sep, fun h => ((mem _).mp (sub h)).2.1 rfl,
    fun h => ((mem _).mp (sub h)).2.2 rfl, fun σ h => (valid σ h).2.2, ?_⟩
  intro σ
  rw [← mem σ]
  constructor
  · rintro (h | h)
    · exact sub h
    · have hh := closed _ (sub h)
      rw [show conjEmbedding (conjEmbedding σ) = σ from inv σ] at hh
      exact hh
  · intro h
    rw [← cover] at h
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl h
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (by simpa only [show conjEmbedding (conjEmbedding τ) = τ from inv τ] using hτ)

end Q484.TraceNext
