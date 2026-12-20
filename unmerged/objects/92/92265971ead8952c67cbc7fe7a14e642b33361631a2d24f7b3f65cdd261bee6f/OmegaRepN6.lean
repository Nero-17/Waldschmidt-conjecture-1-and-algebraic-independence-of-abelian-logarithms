import Q484.Curve.ProjectiveCoordinates
import Q484.Curve.ExtendedEnd
import Q484.Rank.PowerBaseMul
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
local notation "Ω" => AlgebraicClosure ℚ
variable (E : AbelianVariety ℚ) {L : Type} [Field L] [CharZero L] [Algebra Ω L]

def omegaForget : (powerBaseObject E).pointsOver L →+ E.pointsOver L :=
  let T := Over.mk (fieldSpecMap Ω L)
  let e := (Over.mapPullbackAdj (fieldSpecMap ℚ Ω)).homEquiv T E.variety
  let i : Over.mk (fieldSpecMap ℚ L) ⟶ (Over.map (fieldSpecMap ℚ Ω)).obj T :=
    Over.homMk (𝟙 _) (by
      rw [Category.id_comp]
      change fieldSpecMap Ω L ≫ fieldSpecMap ℚ Ω = fieldSpecMap ℚ L
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact Subsingleton.elim _ _)
  let f := fun x : (powerBaseObject E).pointsOver L => Additive.ofMul (i ≫ e.symm x.toMul)
  have h (x y : (powerBaseObject E).pointsOver L) : f (x+y) = f x + f y := by
    have hm (u v : (Over.map (fieldSpecMap ℚ Ω)).obj T ⟶ E.variety) : e (u * v) = e u * e v := by
      simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
    have hs : e.symm (x.toMul * y.toMul) = e.symm x.toMul * e.symm y.toMul := by
      apply e.injective
      exact (e.apply_symm_apply _).trans ((hm _ _).trans
        (congrArg₂ (· * ·) (e.apply_symm_apply _) (e.apply_symm_apply _))).symm
    apply Additive.toMul.injective
    change i ≫ e.symm (x.toMul * y.toMul) = (i ≫ e.symm x.toMul) * (i ≫ e.symm y.toMul)
    rw [hs, MonObj.comp_mul]
  { toFun := f
    map_add' := h
    map_zero' := by
      have hz := h 0 0
      rw [zero_add] at hz
      exact add_left_cancel ((add_zero (f 0)).trans hz) |>.symm }

theorem omegaTranslate (c : CubicRepresentatives E) (x : (powerBaseObject E).points)
    (y : (powerBaseObject E).pointsOver L) :
    (c.rep L (omegaForget E (Additive.ofMul (y.toMul ≫ pointTranslation x)))).val ≈
      (descentProjective L).add
        (c.rep L (restrictPoints E.variety (ellipticFieldArrow (algebraMap Ω L))
          ((extendedPoints E).symm x))).val (c.rep L (omegaForget E y)).val := by
  let s : (powerBaseObject E).variety ⟶ fieldSource Ω :=
    Over.homMk (powerBaseObject E).variety.hom (Category.comp_id _)
  have hs : y.toMul ≫ s = fieldPointArrow Ω L := Over.OverMorphism.ext (Over.w y.toMul)
  have he : Additive.ofMul (y.toMul ≫ pointTranslation x) = (powerBaseObject E).extend L x + y := by
    apply Additive.toMul.injective
    change y.toMul ≫ ((s ≫ x.toMul) * 𝟙 _) = (fieldPointArrow Ω L ≫ x.toMul) * y.toMul
    rw [MonObj.comp_mul, ← Category.assoc, hs, Category.comp_id]
  have hc : omegaForget E ((powerBaseObject E).extend L x) =
      restrictPoints E.variety (ellipticFieldArrow (algebraMap Ω L)) ((extendedPoints E).symm x) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (fieldSpecMap Ω L ≫ x.toMul.left) ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      fieldSpecMap Ω L ≫ x.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
    exact (Category.id_comp _).trans (Category.assoc _ _ _)
  rw [he,map_add,hc]
  exact c.plus L _ _

theorem omegaGeneric (c : CubicRepresentatives E) [IsIntegral (powerBaseObject E).variety.left] :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra Ω F)
      (y : (powerBaseObject E).pointsOver F),
      y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint (powerBaseObject E).variety.left ∧
      ∀ x : (powerBaseObject E).points,
        (c.rep F (omegaForget E (Additive.ofMul (y.toMul ≫ pointTranslation x)))).val ≈
          (descentProjective F).add
            (c.rep F (restrictPoints E.variety (ellipticFieldArrow (algebraMap Ω F))
              ((extendedPoints E).symm x))).val (c.rep F (omegaForget E y)).val := by
  let X := (powerBaseObject E).variety
  let z := genericPoint X.left
  let F := X.left.residueField z
  let f : Spec (.of F) ⟶ X.left := X.left.fromSpecResidueField z
  let φ : Ω →+* F := (Spec.preimage (f ≫ X.hom)).hom
  letI : Algebra Ω F := φ.toAlgebra
  letI : CharZero F := ⟨by
    intro m n h
    apply Nat.cast_injective (R := Ω)
    apply φ.injective
    simpa only [map_natCast] using h⟩
  have hf : f ≫ X.hom = fieldSpecMap Ω F := (Spec.map_preimage (f ≫ X.hom)).symm
  let y : (powerBaseObject E).pointsOver F := Additive.ofMul (Over.homMk f hf)
  exact ⟨F, inferInstance, inferInstance, inferInstance, y, Scheme.fromSpecResidueField_apply z _,
    fun x => omegaTranslate E c x y⟩

#print axioms omegaGeneric
end
end Q484.Unnumbered

