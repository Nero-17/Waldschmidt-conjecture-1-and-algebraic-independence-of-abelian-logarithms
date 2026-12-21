import JActualMilnePowerComparison
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

private theorem comparisonHomOfProjections {A P Q : AbelianVariety ℚ}
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    (ρ : powerIndex A (AlgebraicClosure ℚ) → (Q.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)] [∀ i, IsMonHom (ρ i)]
    (k : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) Q.variety ρ))
    (f : P.variety ⟶ Q.variety) (hf : ∀ i, f ≫ ρ i = π i) : IsMonHom f := by
  apply isMonHom_of_additive
  intro T x y
  apply Fan.IsLimit.hom_ext k
  intro i
  change ((x.toMul * y.toMul) ≫ f) ≫ ρ i =
    ((x.toMul ≫ f) * (y.toMul ≫ f)) ≫ ρ i
  rw [Category.assoc, hf, MonObj.mul_comp, MonObj.mul_comp]
  simp only [Category.assoc, hf]

theorem actualMilnePowerGroupIso {A P Q : AbelianVariety ℚ}
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    (ρ : powerIndex A (AlgebraicClosure ℚ) → (Q.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)] [∀ i, IsMonHom (ρ i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (k : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) Q.variety ρ)) :
    ∃ e : P.variety ≅ Q.variety,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (∀ i, e.hom ≫ ρ i = π i) ∧ (∀ i, e.inv ≫ π i = ρ i) ∧
      ∀ (T : AbelianVariety ℚ) (x : T.variety ⟶ P.variety) (y : T.variety ⟶ Q.variety),
        (∀ i, x ≫ π i = y ≫ ρ i) ↔ x ≫ e.hom = y := by
  obtain ⟨e,hf,hg,hu⟩ := actualMilnePowerComparison π ρ h k
  exact ⟨e,comparisonHomOfProjections π ρ k e.hom hf,
    comparisonHomOfProjections ρ π h e.inv hg,hf,hg,hu⟩

end Q484.Main
