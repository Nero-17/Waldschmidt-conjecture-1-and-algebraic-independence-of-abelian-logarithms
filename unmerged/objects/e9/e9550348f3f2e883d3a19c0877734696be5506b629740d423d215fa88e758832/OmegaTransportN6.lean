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
    rw [Category.id_comp, Category.id_comp, ← hφ, Category.assoc]
  have ht : ⊤ ≤ y.toMul.left ⁻¹ᵁ U := by
    intro q _
    change y.toMul.left q ∈ U
    rw [Subsingleton.elim q (⊥ : PrimeSpectrum F)]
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

#print axioms omega_transport
end
end Q484.Unnumbered

