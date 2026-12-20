import JKTrace

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout
open scoped Classical NumberField

/-- The complex obstruction may be applied to a conjugation-stable
predicate without an input choice of separated representatives. -/
theorem traceRepresentedAway {F : Type} [Field F] [NumberField F]
    (σ₀ : F →ₐ[ℚ] ℂ) (nonreal : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (good : (F →ₐ[ℚ] ℂ) → Prop)
    (stable : ∀ σ, good σ → good (conjEmbedding σ)) :
    ∃ reps : Finset (F →ₐ[ℚ] ℂ),
      (∀ σ ∈ reps, conjEmbedding σ ∉ reps) ∧ ¬represented reps σ₀ ∧
      (∀ σ ∈ reps, good σ) ∧
      ∀ σ, represented reps σ ↔ good σ ∧ σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
  classical
  obtain ⟨reps, sep, _, _, valid, cover⟩ :=
    separateTraceEmbeddings σ₀ nonreal good stable
  have spec (σ : F →ₐ[ℚ] ℂ) :
      represented reps σ ↔ good σ ∧ σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
    rw [← cover σ]
    unfold represented
    first | rfl | exact or_comm | simp [Finset.mem_union]
  exact ⟨reps, sep, fun h => ((spec σ₀).mp h).2.1 rfl, valid, spec⟩

end Q484.TraceNext
