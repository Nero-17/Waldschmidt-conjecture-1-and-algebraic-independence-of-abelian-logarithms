import JVHeightCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart

namespace Q484.AddChange

set_option backward.isDefEq.respectTransparency false

theorem openIsoOfSameRange {X A B : Scheme.{0}} (f : A ⟶ X) (g : B ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : Set.range f = Set.range g) :
    ∃ i : A ≅ B, i.hom ≫ g = f ∧ i.inv ≫ f = g := by
  let t := IsOpenImmersion.lift g f h.le
  let u := IsOpenImmersion.lift f g h.ge
  have ht : t ≫ g = f := IsOpenImmersion.lift_fac _ _ _
  have hu : u ≫ f = g := IsOpenImmersion.lift_fac _ _ _
  have htu : t ≫ u = 𝟙 A := by
    apply (cancel_mono f).mp
    rw [Category.assoc, hu, ht, Category.id_comp]
  have hut : u ≫ t = 𝟙 B := by
    apply (cancel_mono g).mp
    rw [Category.assoc, ht, hu, Category.id_comp]
  exact ⟨⟨t, u, htu, hut⟩, ht, hu⟩

theorem jointPivotPullOfSameRange {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}}
    (e d : X ⟶ space (Fin n) K) (s : X ⟶ space (Fin n × Fin n) K)
    (p : Fin n × Fin n)
    (r : (jointPivotOpen e d p).toScheme ⟶ (U K p).toScheme)
    (hr : (jointPivotOpen e d p).ι ≫ s = r ≫ (U K p).ι)
    (h : Set.range (pullback.fst s (U K p).ι) = Set.range (jointPivotOpen e d p).ι) :
    ∃ i : pullback s (U K p).ι ≅ (jointPivotOpen e d p).toScheme,
      i.hom ≫ (jointPivotOpen e d p).ι = pullback.fst s (U K p).ι ∧
      i.hom ≫ r = pullback.snd s (U K p).ι ∧
      i.inv ≫ pullback.fst s (U K p).ι = (jointPivotOpen e d p).ι ∧
      i.inv ≫ pullback.snd s (U K p).ι = r := by
  obtain ⟨i, hi, hj⟩ := openIsoOfSameRange (pullback.fst s (U K p).ι)
    (jointPivotOpen e d p).ι h
  refine ⟨i, hi, ?_, hj, ?_⟩
  · apply (cancel_mono (U K p).ι).mp
    rw [Category.assoc, ← hr, ← Category.assoc, hi, pullback.condition]
  · apply (cancel_mono (U K p).ι).mp
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hj, hr]

end Q484.AddChange
