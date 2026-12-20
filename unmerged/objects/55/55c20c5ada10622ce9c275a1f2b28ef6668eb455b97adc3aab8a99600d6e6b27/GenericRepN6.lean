import Q484.Curve.ProjectiveCoordinates
import Q484.Geometry.Translations
import Q484.Curve.StollFieldAlgebra

namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve
open scoped CategoryTheory.MonObj Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem translate_rep (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (x : E.points) {L : Type} [Field L] [CharZero L] (y : E.pointsOver L) :
    (c.rep L (Additive.ofMul (y.toMul ≫ pointTranslation x))).val ≈
      (descentProjective L).add (c.rep L (E.extend L x)).val (c.rep L y).val := by
  let s : E.variety ⟶ fieldSource ℚ := Over.homMk E.variety.hom (Category.comp_id _)
  have hs : y.toMul ≫ s = fieldPointArrow ℚ L := Over.OverMorphism.ext (Over.w y.toMul)
  have he : Additive.ofMul (y.toMul ≫ pointTranslation x) = E.extend L x + y := by
    apply Additive.toMul.injective
    change y.toMul ≫ ((s ≫ x.toMul) * 𝟙 E.variety) =
      (fieldPointArrow ℚ L ≫ x.toMul) * y.toMul
    rw [MonObj.comp_mul, ← Category.assoc, hs, Category.comp_id]
  rw [he]
  exact c.plus L _ _

theorem generic_translate_rep (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral E.variety.left] :
    letI := stollFieldAlgebra E.variety
    letI : CharZero E.variety.left.functionField :=
      CharZero.of_injective_algebraMap (algebraMap ℚ E.variety.left.functionField).injective
    ∃ y : E.pointsOver E.variety.left.functionField,
      y.toMul.left = E.variety.left.fromSpecStalk (genericPoint E.variety.left) ∧
      ∀ x : E.points,
        (c.rep _ (Additive.ofMul (y.toMul ≫ pointTranslation x))).val ≈
        (descentProjective _).add (c.rep _ (E.extend _ x)).val (c.rep _ y).val := by
  letI := stollFieldAlgebra E.variety
  letI : CharZero E.variety.left.functionField :=
    CharZero.of_injective_algebraMap (algebraMap ℚ E.variety.left.functionField).injective
  let f := E.variety.left.fromSpecStalk (genericPoint E.variety.left)
  have hf : f ≫ E.variety.hom = fieldSpecMap ℚ E.variety.left.functionField := by
    rw [← Spec.map_preimage (f ≫ E.variety.hom)]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => by simpa using map_ratCast (Spec.preimage (f ≫ E.variety.hom)).hom a
  let y : E.pointsOver E.variety.left.functionField := Additive.ofMul (Over.homMk f hf)
  exact ⟨y,rfl,fun x => translate_rep E c x y⟩

#print axioms generic_translate_rep
end
end Q484.Unnumbered

