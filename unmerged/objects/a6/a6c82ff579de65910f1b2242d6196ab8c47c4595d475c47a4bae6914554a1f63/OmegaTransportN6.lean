import Q484.Curve.StollDualGeneric
import Q484.Unnumbered.OmegaRepN6
import Q484.Unnumbered.OmegaResidueN6
import Q484.Geometry.UltraSpecialization
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
local notation "Ω" => AlgebraicClosure ℚ

theorem omega_transport (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    {F : Type} [Field F] [CharZero F] [Algebra Ω F]
    (y z : (powerBaseObject E).pointsOver F)
    (φ : F →+* F) (hφ : Spec.map (CommRingCat.ofHom φ) ≫ y.toMul.left = z.toMul.left)
    (U : (powerBaseObject E).variety.left.Opens)
    (s : Fin 3 → Γ((powerBaseObject E).variety.left,U))
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U)
    (hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ U)
    (hs : ∀ i, sectionValue U (s i) y.toMul.left hy = (c.rep F (omegaForget E y)).val i) :
    (c.rep F (omegaForget E z)).val ≈ (fun i => sectionValue U (s i) z.toMul.left hz) := by
  have he : omegaForget E z = restrictPoints E.variety (ellipticFieldArrow φ) (omegaForget E y) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ z.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      Spec.map (CommRingCat.ofHom φ) ≫ 𝟙 _ ≫ y.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
    rw [Category.id_comp, Category.id_comp, ← hφ]
    exact Category.assoc _ _ _
  have ht : ⊤ ≤ y.toMul.left ⁻¹ᵁ U := by
    intro q _
    change y.toMul.left q ∈ U
    rw [Subsingleton.elim (α := PrimeSpectrum F) q (⊥ : PrimeSpectrum F)]
    exact hy
  have hv : (fun i => sectionValue U (s i) z.toMul.left hz) =
      φ ∘ (c.rep F (omegaForget E y)).val := by
    funext i
    rw [Function.comp_apply, ← hs]
    generalize z.toMul.left = f at hz hφ ⊢
    have hf : Spec.map (CommRingCat.ofHom φ) ≫ y.toMul.left = f := by assumption
    subst f
    exact sectionValue_comp_spec_map φ y.toMul.left U (s i) ht hz
  rw [hv, he]
  exact c.base φ (omegaForget E y)

theorem omega_transport_stalk (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    [CharZero (powerBaseObject E).variety.left.functionField]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    (y : (powerBaseObject E).pointsOver (powerBaseObject E).variety.left.functionField)
    (hf : y.toMul.left = (powerBaseObject E).variety.left.fromSpecStalk
      (genericPoint (powerBaseObject E).variety.left))
    (g : (powerBaseObject E).variety ⟶ (powerBaseObject E).variety)
    (hg : g.left (genericPoint (powerBaseObject E).variety.left) =
      genericPoint (powerBaseObject E).variety.left)
    (U : (powerBaseObject E).variety.left.Opens)
    (s : Fin 3 → Γ((powerBaseObject E).variety.left,U))
    (hy : y.toMul.left (⊥ : PrimeSpectrum (powerBaseObject E).variety.left.functionField) ∈ U)
    (hz : (y.toMul.left ≫ g.left) (⊥ : PrimeSpectrum (powerBaseObject E).variety.left.functionField) ∈ U)
    (hs : ∀ i, sectionValue U (s i) y.toMul.left hy = (c.rep _ (omegaForget E y)).val i) :
    (c.rep _ (omegaForget E (Additive.ofMul (y.toMul ≫ g)))).val ≈
      (fun i => sectionValue U (s i) (y.toMul.left ≫ g.left) hz) := by
  obtain ⟨φ,hφ⟩ := omegaStalk _ g.left hg
  refine omega_transport E c y (Additive.ofMul (y.toMul ≫ g)) φ ?_ U s hy hz hs
  change Spec.map (CommRingCat.ofHom φ) ≫ y.toMul.left = y.toMul.left ≫ g.left
  rw [hf]
  exact hφ

theorem omega_transport_germ (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    [CharZero (powerBaseObject E).variety.left.functionField]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    (y : (powerBaseObject E).pointsOver (powerBaseObject E).variety.left.functionField)
    (hf : y.toMul.left = (powerBaseObject E).variety.left.fromSpecStalk
      (genericPoint (powerBaseObject E).variety.left))
    (g : (powerBaseObject E).variety ⟶ (powerBaseObject E).variety)
    (hg : g.left (genericPoint (powerBaseObject E).variety.left) =
      genericPoint (powerBaseObject E).variety.left)
    (U : (powerBaseObject E).variety.left.Opens)
    (s : Fin 3 → Γ((powerBaseObject E).variety.left,U))
    (hy : y.toMul.left (⊥ : PrimeSpectrum (powerBaseObject E).variety.left.functionField) ∈ U)
    (hz : (y.toMul.left ≫ g.left) (⊥ : PrimeSpectrum (powerBaseObject E).variety.left.functionField) ∈ U)
    (hu : genericPoint (powerBaseObject E).variety.left ∈ U)
    (hs : ∀ i, (powerBaseObject E).variety.left.presheaf.germ U _ hu (s i) =
      (c.rep _ (omegaForget E y)).val i) :
    (c.rep _ (omegaForget E (Additive.ofMul (y.toMul ≫ g)))).val ≈
      (fun i => sectionValue U (s i) (y.toMul.left ≫ g.left) hz) := by
  refine omega_transport_stalk E c y hf g hg U s hy hz ?_
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  intro i
  refine Eq.trans ?_ (hs i)
  generalize y.toMul.left = f at hf hy ⊢
  subst f
  exact stollGenericValue (powerBaseObject E).variety U (s i)

#print axioms omega_transport_germ

#print axioms omega_transport_stalk

#print axioms omega_transport
end
end Q484.Unnumbered

