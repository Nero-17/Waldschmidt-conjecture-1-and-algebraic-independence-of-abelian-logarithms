import Q484.Geometry.Adapted
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry

theorem generic_section_injective {X : Scheme.{0}} [IsIntegral X] {F : Type} [Field F]
    (y : Spec (.of F) ⟶ X) (hy : y (⊥ : PrimeSpectrum F) = genericPoint X)
    (U : X.Opens) (hu : y (⊥ : PrimeSpectrum F) ∈ U) :
    Function.Injective (fun s : Γ(X,U) => sectionValue U s y hu) := by
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  have h : genericPoint X = y (IsLocalRing.closedPoint F) :=
    hy.symm.trans (congrArg y (Subsingleton.elim _ _))
  let f : X.functionField ⟶ CommRingCat.of F :=
    (X.presheaf.stalkCongr (.of_eq h)).hom ≫ Scheme.stalkClosedPointTo y
  have he : ⊤ ≤ y ⁻¹ᵁ U := by
    intro z _
    change y z ∈ U
    rw [Subsingleton.elim z (⊥ : PrimeSpectrum F)]
    exact hu
  have eq : X.germToFunctionField U ≫ f =
      y.appLE U ⊤ he ≫ (Scheme.ΓSpecIso (.of F)).hom := by
    unfold f Scheme.germToFunctionField
    erw [TopCat.Presheaf.stalkCongr_hom, ← Category.assoc,
      TopCat.Presheaf.germ_stalkSpecializes, Scheme.germ_stalkClosedPointTo,
      Scheme.Hom.appLE, Category.assoc]
    rfl
  intro s t hst
  apply X.germToFunctionField_injective U
  apply f.hom.injective
  change (X.germToFunctionField U ≫ f) s = (X.germToFunctionField U ≫ f) t
  rw [eq]
  exact hst

theorem generic_translate {X Y : Scheme.{0}} [IsIntegral X] {F K : Type} [Field F] [Field K]
    (y : Spec (.of F) ⟶ X) (hy : y (⊥ : PrimeSpectrum F) = genericPoint X)
    (g : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (h : V ≤ g ⁻¹ᵁ U)
    (s : Γ(Y,U)) (t : Γ(X,V)) (hv : y (⊥ : PrimeSpectrum F) ∈ V)
    (eq : sectionValue U s (y ≫ g) (h hv) = sectionValue V t y hv)
    (x : Spec (.of K) ⟶ X) (hx : x (⊥ : PrimeSpectrum K) ∈ V) :
    sectionValue U s (x ≫ g) (h hx) = sectionValue V t x hx := by
  have e : g.appLE U V h s = t :=
    generic_section_injective y hy V hv ((sectionValue_pullLE g U V h s y hv).trans eq)
  rw [← sectionValue_pullLE g U V h s x hx, e]

#print axioms generic_translate
end Q484.Unnumbered
