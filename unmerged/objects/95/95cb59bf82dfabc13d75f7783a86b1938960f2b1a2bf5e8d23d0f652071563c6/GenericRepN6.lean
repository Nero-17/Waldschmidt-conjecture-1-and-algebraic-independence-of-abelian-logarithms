import Q484.Curve.ProjectiveCoordinates
import Q484.Geometry.Translations
import Q484.Curve.StollFieldAlgebra

namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve
open scoped CategoryTheory.MonObj Classical
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true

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
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (y : E.pointsOver L),
      y.toMul.left (⊥ : PrimeSpectrum L) = genericPoint E.variety.left ∧
      ∀ x : E.points,
        (c.rep L (Additive.ofMul (y.toMul ≫ pointTranslation x))).val ≈
        (descentProjective L).add (c.rep L (E.extend L x)).val (c.rep L y).val := by
  let z := genericPoint E.variety.left
  let L := E.variety.left.residueField z
  let f : Spec (.of L) ⟶ E.variety.left := E.variety.left.fromSpecResidueField z
  let φ : ℚ →+* L := (Spec.preimage (f ≫ E.variety.hom)).hom
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply φ.injective
    simpa only [map_natCast] using h⟩
  have hf : f ≫ E.variety.hom = fieldSpecMap ℚ L := by
    have h : Spec.preimage (f ≫ E.variety.hom) = CommRingCat.ofHom (algebraMap ℚ L) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change φ a = algebraMap ℚ L a
      exact DFunLike.congr_fun (Subsingleton.elim φ (algebraMap ℚ L)) a
    rw [← Spec.map_preimage (f ≫ E.variety.hom), h]
    rfl
  let y : E.pointsOver L := Additive.ofMul (Over.homMk f hf)
  exact ⟨L, inferInstance, inferInstance, y, Scheme.fromSpecResidueField_apply z _, fun x => translate_rep E c x y⟩

#print axioms generic_translate_rep
end
end Q484.Unnumbered

