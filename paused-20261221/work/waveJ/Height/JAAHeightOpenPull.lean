import JVHeightCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false

theorem openPullComparison {X Y : Scheme.{0}} (s : X ⟶ Y)
    (V : Y.Opens) (W : X.Opens) (hw : s ⁻¹ᵁ V = W) :
    ∃ (i : pullback s V.ι ≅ W.toScheme) (r : W.toScheme ⟶ V.toScheme),
      i.hom ≫ W.ι = pullback.fst s V.ι ∧
      i.hom ≫ r = pullback.snd s V.ι ∧
      i.inv ≫ pullback.fst s V.ι = W.ι ∧
      i.inv ≫ pullback.snd s V.ι = r ∧
      W.ι ≫ s = r ≫ V.ι := by
  subst W
  have hr : Set.range ((s ⁻¹ᵁ V).ι ≫ s) ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨s x.1, x.2⟩, rfl⟩
  let r := IsOpenImmersion.lift V.ι ((s ⁻¹ᵁ V).ι ≫ s) hr
  have er : r ≫ V.ι = (s ⁻¹ᵁ V).ι ≫ s := IsOpenImmersion.lift_fac _ _ _
  have ht : Set.range (pullback.fst s V.ι) ⊆ Set.range (s ⁻¹ᵁ V).ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨pullback.fst s V.ι x, ?_⟩, rfl⟩
    change ((pullback.fst s V.ι ≫ s) x) ∈ V
    rw [pullback.condition]
    exact (pullback.snd s V.ι x).2
  let t := IsOpenImmersion.lift (s ⁻¹ᵁ V).ι (pullback.fst s V.ι) ht
  have et : t ≫ (s ⁻¹ᵁ V).ι = pullback.fst s V.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have es : t ≫ r = pullback.snd s V.ι := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, er, ← Category.assoc, et, pullback.condition]
  let l := pullback.lift (s ⁻¹ᵁ V).ι r er.symm
  have el : l ≫ pullback.fst s V.ι = (s ⁻¹ᵁ V).ι := pullback.lift_fst _ _ _
  have em : l ≫ pullback.snd s V.ι = r := pullback.lift_snd _ _ _
  have e₁ : t ≫ l = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, el, et, Category.id_comp]
    · rw [Category.assoc, em, es, Category.id_comp]
  have e₂ : l ≫ t = 𝟙 _ := by
    apply (cancel_mono (s ⁻¹ᵁ V).ι).mp
    rw [Category.assoc, et, el, Category.id_comp]
  exact ⟨⟨t, l, e₁, e₂⟩, r, et, es, el, em, er.symm⟩

theorem jointPivotOpenPull {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}}
    (e d : X ⟶ space (Fin n) K) (s : X ⟶ space (Fin n × Fin n) K)
    (p : Fin n × Fin n) (h : ∀ q x, x ∈ jointPivotOpen e d q →
      (s x ∈ U K p ↔ e x ∈ U K p.1 ∧ d x ∈ U K p.2)) :
    ∃ (i : pullback s (U K p).ι ≅ (jointPivotOpen e d p).toScheme)
      (r : (jointPivotOpen e d p).toScheme ⟶ (U K p).toScheme),
      i.hom ≫ (jointPivotOpen e d p).ι = pullback.fst s (U K p).ι ∧
      i.hom ≫ r = pullback.snd s (U K p).ι ∧
      i.inv ≫ pullback.fst s (U K p).ι = (jointPivotOpen e d p).ι ∧
      i.inv ≫ pullback.snd s (U K p).ι = r ∧
      (jointPivotOpen e d p).ι ≫ s = r ≫ (U K p).ι :=
  openPullComparison s (U K p) _ (jointPivotPreimage e d s p h)

end Q484.AddChange
