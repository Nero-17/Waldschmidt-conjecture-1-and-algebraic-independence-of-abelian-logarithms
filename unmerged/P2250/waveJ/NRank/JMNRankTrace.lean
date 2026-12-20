import JKTrace
namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout
open scoped Classical NumberField

theorem traceMassAfterRemoval {F : Type} [Field F] [NumberField F]
    (σ₀ : F →ₐ[ℚ] ℂ) (nonreal : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (good : (F →ₐ[ℚ] ℂ) → Prop)
    (stable : ∀ σ, good σ → good (conjEmbedding σ)) :
    ∃ reps : Finset (F →ₐ[ℚ] ℂ),
      (∀ σ ∈ reps, conjEmbedding σ ∉ reps) ∧
      σ₀ ∉ reps ∧ conjEmbedding σ₀ ∉ reps ∧
      (∀ σ ∈ reps, good σ) ∧
      (Finset.univ.filter good).card ≤ 2 * reps.card + 2 ∧
      ((Finset.univ.filter good).card : ℝ) / (Module.finrank ℚ F : ℝ) -
        2 / (Module.finrank ℚ F : ℝ) ≤
        2 * (reps.card : ℝ) / (Module.finrank ℚ F : ℝ) := by
  classical
  obtain ⟨reps, sep, h₀, hc, valid, cover⟩ :=
    separateTraceEmbeddings σ₀ nonreal good stable
  have inv (σ : F →ₐ[ℚ] ℂ) : conjEmbedding (conjEmbedding σ) = σ := by
    apply AlgHom.ext
    intro x
    change star (star (σ x)) = σ x
    exact star_star _
  have sub : Finset.univ.filter good ⊆
      (reps ∪ reps.image (fun σ => conjEmbedding σ)) ∪ {σ₀, conjEmbedding σ₀} := by
    intro σ h
    by_cases h₁ : σ = σ₀
    · simp [h₁]
    by_cases h₂ : σ = conjEmbedding σ₀
    · simp [h₂]
    apply Finset.mem_union_left
    rcases (cover σ).mpr ⟨(Finset.mem_filter.mp h).2, h₁, h₂⟩ with hr | hr
    · exact Finset.mem_union_left _ hr
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hr, inv σ⟩)
  have count : (Finset.univ.filter good).card ≤ 2 * reps.card + 2 := by
    have pair : ({σ₀, conjEmbedding σ₀} : Finset _).card = 2 := by
      simp [Ne.symm (nonreal σ₀)]
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [pair, two_mul]
    exact add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add le_rfl Finset.card_image_le)) le_rfl
  refine ⟨reps, sep, h₀, hc, valid, count, ?_⟩
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast count

end Q484.TraceNext
