import JMilne2Power
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilnePowerComparison {A P Q : AbelianVariety ℚ}
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    (ρ : powerIndex A (AlgebraicClosure ℚ) → (Q.variety ⟶ A.variety))
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (k : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) Q.variety ρ)) :
    ∃ e : P.variety ≅ Q.variety,
      (∀ i, e.hom ≫ ρ i = π i) ∧ (∀ i, e.inv ≫ π i = ρ i) ∧
      ∀ (T : AbelianVariety ℚ) (x : T.variety ⟶ P.variety) (y : T.variety ⟶ Q.variety),
        (∀ i, x ≫ π i = y ≫ ρ i) ↔ x ≫ e.hom = y := by
  let f := Fan.IsLimit.lift k π
  let g := Fan.IsLimit.lift h ρ
  have hf : ∀ i, f ≫ ρ i = π i := fun i => Fan.IsLimit.fac k π i
  have hg : ∀ i, g ≫ π i = ρ i := fun i => Fan.IsLimit.fac h ρ i
  have fg : f ≫ g = 𝟙 _ := by
    apply Fan.IsLimit.hom_ext h
    intro i
    change (f ≫ g) ≫ π i = 𝟙 P.variety ≫ π i
    rw [Category.assoc, hg, hf, Category.id_comp]
  have gf : g ≫ f = 𝟙 _ := by
    apply Fan.IsLimit.hom_ext k
    intro i
    change (g ≫ f) ≫ ρ i = 𝟙 Q.variety ≫ ρ i
    rw [Category.assoc, hf, hg, Category.id_comp]
  refine ⟨⟨f,g,fg,gf⟩,hf,hg,?_⟩
  intro T x y
  change (∀ i, x ≫ π i = y ≫ ρ i) ↔ x ≫ f = y
  constructor
  · intro he
    apply Fan.IsLimit.hom_ext k
    intro i
    change (x ≫ f) ≫ ρ i = y ≫ ρ i
    rw [Category.assoc, hf, he]
  · intro he i
    rw [← he, Category.assoc, hf]

end Q484.Main
