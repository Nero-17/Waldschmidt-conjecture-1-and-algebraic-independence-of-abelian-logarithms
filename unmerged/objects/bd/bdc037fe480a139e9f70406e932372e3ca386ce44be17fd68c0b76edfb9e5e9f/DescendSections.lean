import Q484.HeightFull.ActionRankLocalizeLimit

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull

theorem descendSections {D E X Z : Scheme} (b : D ⟶ Z) (π : X ⟶ D)
    (i : E ⟶ D) [IsOpenImmersion i] (V : Z.Opens) (h : i.opensRange = b ⁻¹ᵁ V)
    (s : E ⟶ X) (hs : s ≫ π = i) :
    ∃ t : (b ⁻¹ᵁ V).toScheme ⟶ X, t ≫ π = (b ⁻¹ᵁ V).ι := by
  have hr : Set.range (b ⁻¹ᵁ V).ι ⊆ Set.range i := by
    rw [Scheme.Opens.range_ι, ← h]
    exact Set.Subset.rfl
  refine ⟨IsOpenImmersion.lift i _ hr ≫ s, ?_⟩
  rw [Category.assoc, hs, IsOpenImmersion.lift_fac]

theorem descendSectionsGeneric {D B G X Z : Scheme} (b : D ⟶ Z)
    (a : D ⟶ B) (w : B ⟶ D) (hw : a ≫ w = 𝟙 D)
    (e : G ⟶ X) (arrow : G ⟶ B) (π : X ⟶ D) (hp : e ≫ π = arrow ≫ w)
    {n : ℕ} (U : Fin n → B.Opens) (V : Fin n → Z.Opens)
    (hV : ∀ j, b ⁻¹ᵁ V j = a ⁻¹ᵁ U j)
    (sec : ∀ j, ∃ s : (U j).toScheme ⟶ G, s ≫ arrow = (U j).ι) :
    ∃ lift : ∀ j, (b ⁻¹ᵁ V j).toScheme ⟶ X, ∀ j, lift j ≫ π = (b ⁻¹ᵁ V j).ι := by
  refine Classical.axiomOfChoice (β := fun j : Fin n => (b ⁻¹ᵁ V j).toScheme ⟶ X) (r := fun j t => t ≫ π = (b ⁻¹ᵁ V j).ι) ?_
  intro j
  obtain ⟨s, hs⟩ := sec j
  have hr : Set.range ((b ⁻¹ᵁ V j).ι ≫ a) ⊆ Set.range (U j).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : Set.range (b ⁻¹ᵁ V j).ι ⊆ (a ⁻¹ᵁ U j : D.Opens) := by
      rw [Scheme.Opens.range_ι, hV j]
    exact hx (show (b ⁻¹ᵁ V j).ι x ∈ Set.range (b ⁻¹ᵁ V j).ι from ⟨x,rfl⟩)
  refine ⟨IsOpenImmersion.lift (U j).ι _ hr ≫ s ≫ e, ?_⟩
  rw [Category.assoc, Category.assoc, hp, ← Category.assoc s, hs,
    ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hw, Category.comp_id]

#print axioms descendSections
#print axioms descendSectionsGeneric
end Q484.HeightFull


