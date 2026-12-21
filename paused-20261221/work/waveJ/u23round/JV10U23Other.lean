import JPath1431Weight
import JPack1431Conjugate
namespace Q484.TraceFull
open Q484.Criterion NumberField
open scoped Classical NumberField

theorem v10_other {F I : Type} [Field F] [NumberField F] [Fintype I]
    (σ₀ : F →ₐ[ℚ] ℂ) (good : (F →ₐ[ℚ] ℂ) → Prop)
    (hfree : ∀ σ, good σ → conjEmbedding σ ≠ σ)
    (hother : ∀ σ, good σ → σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀)
    (D a ε : ℝ) (x : I → F) (Y : (F →ₐ[ℚ] ℂ) → I → ℂ)
    (hw : D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤ ((Finset.univ.filter good).card : ℝ))
    (herr : ∀ σ, good σ → ∑ i, ‖σ (x i) - Y σ i‖ ^ 2 ≤ ε ^ 2) :
    ∃ (s : Finset (F →ₐ[ℚ] ℂ)) (Z : (F →ₐ[ℚ] ℂ) → I → ℂ),
      Disjoint s (s.image conjEmbedding) ∧
      D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤ 2 * (s.card : ℝ) ∧
      (∀ σ, good σ → Z σ = Y σ) ∧
      ∀ σ ∈ s ∪ s.image conjEmbedding, σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ ∧
        ∑ i, ‖σ (x i) - Z σ i‖ ^ 2 ≤ ε ^ 2 := by
  obtain ⟨_,_,Z,hZ,herr'⟩ := pack1431_conjugate good _ ε x Y hw herr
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
  refine ⟨s,Z,hd,hw',hZ,?_⟩
  intro σ h
  have hg : good σ ∨ good (conjEmbedding σ) := by
    rcases Finset.mem_union.mp h with hs | hi
    · exact (Finset.mem_filter.mp hs).2.1
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hi
      rw [conjEmbedding_twice]
      exact Or.symm (Finset.mem_filter.mp hτ).2.1
  refine ⟨?_,?_,herr' σ hg⟩
  · rintro rfl
    exact hg.elim (fun h => (hother _ h).1 rfl) (fun h => (hother _ h).2 rfl)
  · intro he
    rw [he,conjEmbedding_twice] at hg
    exact hg.elim (fun h => (hother _ h).2 rfl) (fun h => (hother _ h).1 rfl)
end Q484.TraceFull
