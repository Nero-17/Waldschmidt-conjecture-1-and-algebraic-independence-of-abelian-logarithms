import U23ChosenModelFrob

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression Q484.Quant
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private noncomputable def n10Pick (S : Finset (F →ₐ[ℚ] ℂ)) :=
  let e := Fintype.equivFin (F →ₐ[ℚ] ℂ)
  S.filter fun σ => conjEmbedding σ ∉ S ∨ e σ ≤ e (conjEmbedding σ)

private theorem n10PickFacts (S : Finset (F →ₐ[ℚ] ℂ))
    (hf : ∀ σ ∈ S, conjEmbedding σ ≠ σ) :
    n10Pick S ⊆ S ∧ Disjoint (n10Pick S) ((n10Pick S).image conjEmbedding) ∧
    n10Pick S ∪ (n10Pick S).image conjEmbedding = S ∪ S.image conjEmbedding ∧
    (S ∪ S.image conjEmbedding).card = 2 * (n10Pick S).card := by
  let e := Fintype.equivFin (F →ₐ[ℚ] ℂ)
  have sub : n10Pick S ⊆ S := Finset.filter_subset _ _
  have sep : ∀ σ ∈ n10Pick S, conjEmbedding σ ∉ n10Pick S := by
    intro σ hs ht
    have a : e σ ≤ e (conjEmbedding σ) :=
      (Finset.mem_filter.mp hs).2.resolve_left (not_not.mpr (sub ht))
    have b : e (conjEmbedding σ) ≤ e (conjEmbedding (conjEmbedding σ)) :=
      (Finset.mem_filter.mp ht).2.resolve_left (not_not.mpr (by
        rw [conjEmbedding_twice]
        exact sub hs))
    rw [conjEmbedding_twice] at b
    exact hf σ (sub hs) (e.injective (le_antisymm b a))
  have cover : ∀ σ ∈ S, represented (n10Pick S) σ := by
    intro σ hs
    by_cases h : e σ ≤ e (conjEmbedding σ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hs, Or.inr h⟩)
    by_cases ht : conjEmbedding σ ∈ S
    · refine Or.inr (Finset.mem_filter.mpr ⟨ht, Or.inr ?_⟩)
      rw [conjEmbedding_twice]
      exact le_of_not_ge h
    exact Or.inl (Finset.mem_filter.mpr ⟨hs, Or.inl ht⟩)
  have eq : n10Pick S ∪ (n10Pick S).image conjEmbedding = S ∪ S.image conjEmbedding := by
    ext σ
    rw [← u23_represented_union, ← u23_represented_union]
    constructor
    · rintro (h|h)
      · exact Or.inl (sub h)
      · exact Or.inr (sub h)
    · rintro (h|h)
      · exact cover σ h
      · simpa only [conjEmbedding_twice] using
          represented_stable _ _ (cover (conjEmbedding σ) h)
  refine ⟨sub, Finset.disjoint_left.mpr ?_, eq, ?_⟩
  · intro σ hs ht
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp ht
    exact sep τ hτ hs
  · have he : S ∪ S.image conjEmbedding = Finset.univ.filter (represented (n10Pick S)) := by
      rw [← eq]
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, u23_represented_union]
    rw [he, represented_card _ sep]

/- N10Places 在样本与精度之前调用 n10WeightedSiteSelection，所得 reps、hdis、
hwgt 接 N10RepresentativeReadPacket:132–134，末项限制到 reps 后接 :177。
原件须由逐层好站点构造消去 S、hf、hw 及样本模型前提。有限处 hfit、
N4 备选条件仍归父项，123Cond 排除指定复处另需 hother。 -/
theorem n10WeightedSiteSelection {V L : Type} (places : Finset V) (R C : ℝ)
    (S : V → L → Finset (F →ₐ[ℚ] ℂ))
    (hf : ∀ v ∈ places, ∀ j σ, σ ∈ S v j → conjEmbedding σ ≠ σ)
    (hw : ∀ v ∈ places, ∀ j, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
      ((S v j ∪ (S v j).image conjEmbedding).card : ℝ)) :
    ∃ reps : V → L → Finset (F →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ j, reps v j ⊆ S v j) ∧
      (∀ v ∈ places, ∀ j, Disjoint (reps v j) ((reps v j).image conjEmbedding)) ∧
      (∀ v ∈ places, ∀ j, reps v j ∪ (reps v j).image conjEmbedding =
        S v j ∪ (S v j).image conjEmbedding) ∧
      (∀ v ∈ places, ∀ j, (S v j).card ≤ 2 * (reps v j).card) ∧
      (∀ v ∈ places, ∀ j, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((reps v j).card : ℝ)) ∧
      ∀ (n m N ℓ : ℕ) (sample : V → L → SliceArray n m N ℓ F)
        (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A digits ρ : ℕ) (B budget gap : ℝ),
        (∀ v ∈ places, ∀ j σ, σ ∈ S v j →
          RegisterModel H I n m N ℓ A digits ρ B budget gap ((sample v j).map σ)) →
        ∀ v ∈ places, ∀ j σ, σ ∈ S v j ∪ (S v j).image conjEmbedding →
          RegisterModel H I n m N ℓ A digits ρ B budget gap ((sample v j).map σ) := by
  have facts := fun v hv j => n10PickFacts (S v j) (hf v hv j)
  refine ⟨fun v j => n10Pick (S v j), fun v hv j => (facts v hv j).1,
    fun v hv j => (facts v hv j).2.1, fun v hv j => (facts v hv j).2.2.1, ?_, ?_, ?_⟩
  · intro v hv j
    rw [← (facts v hv j).2.2.2]
    exact Finset.card_le_card (fun _ h => Finset.mem_union.mpr (Or.inl h))
  · intro v hv j
    have h := hw v hv j
    rw [(facts v hv j).2.2.2, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  · intro n m N ℓ sample H I _ _ _ _ A digits ρ B budget gap model v hv j σ hs
    exact represented_register (S v j) (sample v j) (model v hv j) σ
      ((u23_represented_union _ _).mpr hs)

#print axioms n10WeightedSiteSelection
end Q484.ExtensionsFull
