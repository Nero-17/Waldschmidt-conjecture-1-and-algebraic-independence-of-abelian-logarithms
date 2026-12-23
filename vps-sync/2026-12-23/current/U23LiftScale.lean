import Q484.Criterion.ConjugatePlaces
import Q484.TraceFull.AsymSymbols
import Q484.TraceFull.Two

namespace Q484.TraceFull
open Filter NumberField Q484.Scales
open scoped NumberField Classical

theorem u23_lift_scale {seq D : ℕ → ℕ} (paper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) (a b C : ℝ) (growth : ℕ) :
    ∃ C₀ : ℕ, ∀ᶠ j in atTop,
      let stage := auxU k (seq j)
      let digits : ℕ := 2 ^ stage
      let B := (2 : ℝ) ^ (seq j ^ C₀)
      let P := precision a (seq j) (D j)
      let R := smoothR (seq j)
      let β := b + 2
      (∀ budget : ℝ, budget ≤ (2 : ℝ) ^ (seq j ^ growth) →
        budget + 2 / (2 : ℝ)^digits ≤ B ∧ budget ≤ 2^digits) ∧
      (2 : ℝ)^(P * R^(β + C + 2)) + 2 / (2 : ℝ)^digits ≤ B ∧
      (2 : ℝ)^(P * R^(β + C + 2)) ≤ 2^digits ∧
      ∀ {F L : Type} [Field F] [NumberField F]
        (places : Finset (Ideal (𝓞 F))) (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
        (lift : Ideal (𝓞 F) → L → F),
        (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
          (fun σ => σ ∈ reps v i ∪ (reps v i).image Q484.Criterion.conjEmbedding),
          ‖σ (lift v i)‖ ≤ (2 : ℝ)^(P * R^(b + 2 + C + 2))) →
        ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
          (fun σ => σ ∈ reps v i ∪ (reps v i).image Q484.Criterion.conjEmbedding),
          ‖σ (lift v i)‖ + 2 / (2 : ℝ)^digits ≤ B ∧ ‖σ (lift v i)‖ ≤ 2^digits := by
  obtain ⟨C₀, h⟩ := asymSymbols paper hk a (b + 2) C growth
  refine ⟨C₀, ?_⟩
  filter_upwards [h] with j hj
  intro stage digits B P R β
  obtain ⟨_, hw, hw', _, hbudget⟩ := hj
  refine ⟨hbudget, hw, hw', ?_⟩
  intro F L _ _ places reps lift hl v hv i σ hσ
  have hσ' := hl v hv i σ hσ
  exact ⟨(add_le_add hσ' le_rfl).trans hw, hσ'.trans hw'⟩

end Q484.TraceFull
