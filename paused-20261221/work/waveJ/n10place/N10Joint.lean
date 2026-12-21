import Q484.TraceFull.Final

namespace Q484.TraceFull
open Q484.Quant Q484.Local
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

/-- The ideal belongs to a sample, before either the matrix entry or the
embedding is selected. Its logarithmic cost is charged only once. -/
theorem n10JointIdeals {V L R S : Type} [Nonempty R] [Nonempty S]
    (sample : V → L → Matrix R S F) (sampleHeight : ℝ)
    (joint : ∀ v i, ∃ d : Ideal (𝓞 F), d ≠ ⊥ ∧
      (∀ r s, IdealClears d (sample v i r s)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm d / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v i r s)‖) ≤ sampleHeight)
    (σ₀ : F →ₐ[ℚ] ℂ) :
    ∃ den : V → L → Ideal (𝓞 F), (∀ v i, den v i ≠ ⊥) ∧
      (∀ v i r s, IdealClears (den v i) (sample v i r s)) ∧
      (∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v i r s)‖) ≤ sampleHeight) ∧
      ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight := by
  choose den hden using joint
  refine ⟨den, fun v i => (hden v i).1, fun v i => (hden v i).2.1,
    fun v i => (hden v i).2.2, ?_⟩
  intro v i
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨s⟩ := ‹Nonempty S›
  refine le_trans (le_add_of_nonneg_right ?_) ((hden v i).2.2 σ₀ r s)
  rw [Real.logb]
  exact div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (by norm_num))

/-- The set and its conjugation law are selected before the precision.
The index V may already include the level. -/
theorem n10FixedPlaces {V L : Type} (radius : V → ℝ) (η : ℝ)
    (model : V → L → ℕ → (F →ₐ[ℚ] ℂ) → Prop)
    (localModels : ∀ v i, ∃ g : (F →ₐ[ℚ] ℂ) → Prop,
      (∀ σ, g σ → g (conjEmbedding σ)) ∧
      radius v ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter g).card : ℝ) ∧
      ∀ n σ, g σ → model v i n σ) :
    ∃ good : V → L → (F →ₐ[ℚ] ℂ) → Prop,
      (∀ v i σ, good v i σ → good v i (conjEmbedding σ)) ∧
      (∀ v i, radius v ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ)) ∧
      ∀ n v i σ, good v i σ → model v i n σ := by
  choose good hgood using localModels
  exact ⟨good, fun v i => (hgood v i).1, fun v i => (hgood v i).2.1,
    fun n v i => (hgood v i).2.2 n⟩

end Q484.TraceFull
