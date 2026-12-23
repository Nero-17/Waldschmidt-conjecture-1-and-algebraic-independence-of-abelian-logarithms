import JResumeTraceGlobal
import Q484.TraceFull.Final
namespace Q484.TraceFull
open Q484.Criterion NumberField
open scoped Classical NumberField

theorem recovery123Cond {F I : Type} [Field F] [NumberField F] [Fintype I]
    (σ₀ : F →ₐ[ℚ] ℂ) (good : (F →ₐ[ℚ] ℂ) → Prop)
    (hfree : ∀ σ, good σ → conjEmbedding σ ≠ σ)
    (hother : ∀ σ, good σ → σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀)
    (D a ε : ℝ) (x : I → F) (Y : (F →ₐ[ℚ] ℂ) → I → ℂ)
    (hw : D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤ ((Finset.univ.filter good).card : ℝ))
    (herr : ∀ σ, good σ → ∑ i, ‖σ (x i) - Y σ i‖ ^ 2 ≤ ε ^ 2)
    (compressed : (I → ℂ) → Prop) (chains : ∀ σ, good σ → compressed (Y σ)) :
    ∃ s : Finset (F →ₐ[ℚ] ℂ),
      Disjoint s (s.image conjEmbedding) ∧
      D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤ 2 * (s.card : ℝ) ∧
      ∀ σ ∈ s, ∃ τ, (τ = σ ∨ τ = conjEmbedding σ) ∧
        τ ≠ σ₀ ∧ τ ≠ conjEmbedding σ₀ ∧
        conjEmbedding τ ≠ σ₀ ∧ conjEmbedding τ ≠ conjEmbedding σ₀ ∧
        compressed (Y τ) ∧
        (∑ i, ‖τ (x i) - Y τ i‖ ^ 2) ≤ ε ^ 2 ∧
        (∑ i, ‖conjEmbedding τ (x i) - star (Y τ i)‖ ^ 2) ≤ ε ^ 2 := by
  let key := Fintype.equivFin (F →ₐ[ℚ] ℂ)
  let s := Finset.univ.filter (fun σ => (good σ ∨ good (conjEmbedding σ)) ∧
    key σ < key (conjEmbedding σ))
  have hd : Disjoint s (s.image conjEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro σ hs hi
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hi
    have hlt := (Finset.mem_filter.mp hs).2.2
    rw [conjEmbedding_twice] at hlt
    exact (not_lt_of_ge (Finset.mem_filter.mp hτ).2.2.le) hlt
  have hsub : Finset.univ.filter good ⊆ s ∪ s.image conjEmbedding := by
    intro σ h
    have hg := (Finset.mem_filter.mp h).2
    have hne : key σ ≠ key (conjEmbedding σ) := fun he => hfree σ hg (key.injective he.symm)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hg,hl⟩))
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨conjEmbedding σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,conjEmbedding_twice σ⟩))
      rw [conjEmbedding_twice]
      exact ⟨Or.inr hg,hl⟩
  have hw' := hw.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (conjEmbedding_involutive F).injective, Nat.cast_add,
    ← two_mul] at hw'
  refine ⟨s,hd,hw',?_⟩
  intro σ hs
  have chooseGood : ∃ τ, (τ = σ ∨ τ = conjEmbedding σ) ∧ good τ := by
    rcases (Finset.mem_filter.mp hs).2.1 with h | h
    · exact ⟨σ, Or.inl rfl, h⟩
    · exact ⟨conjEmbedding σ, Or.inr rfl, h⟩
  obtain ⟨τ,ht,hg⟩ := chooseGood
  obtain ⟨hn,hc⟩ := hother τ hg
  refine ⟨τ,ht,hn,hc,?_,?_,chains τ hg,herr τ hg,
    conjugateSamplePrecision τ x (Y τ) ε (herr τ hg)⟩
  · intro h
    apply hc
    rw [← h, conjEmbedding_twice]
  · exact fun h => hn ((conjEmbedding_involutive F).injective h)
#print axioms recovery123Cond
end Q484.TraceFull
