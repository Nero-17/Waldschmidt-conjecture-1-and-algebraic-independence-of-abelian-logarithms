import Q484.HeightFull.ActionPolarTriple
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem translation_cancel {S : Scheme} {A : Over S} [GrpObj A]
    (x : schemePoints A (Over.mk (𝟙 S))) :
    pointTranslation x ≫ pointTranslation (-x) = 𝟙 A := by
  let p : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (Category.comp_id _)
  have hp : pointTranslation x ≫ p = p := by
    apply Over.OverMorphism.ext
    exact Over.w (pointTranslation x)
  change pointTranslation x ≫ ((p ≫ x.toMul⁻¹) * 𝟙 A) = 𝟙 A
  rw [MonObj.comp_mul, ← Category.assoc, hp, Category.comp_id]
  change (restrictPoints A p (-x) + (restrictPoints A p x + Additive.ofMul (𝟙 A))).toMul = _
  rw [map_neg, neg_add_cancel_left]
  rfl

theorem actionPolarAwayTranslate {K : Type} [Field K] {C : AbelianVariety K}
    (x : schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))) :
    ((pointTranslation x).left ⁻¹ᵁ actionPolarAway C 0) = actionPolarAway C (-x) := by
  ext y
  change (pointTranslation x).left y ∉ Set.range (0 : schemePoints C.variety
    (Over.mk (𝟙 (Spec (CommRingCat.of K))))).toMul.left ↔ y ∉ Set.range (-x).toMul.left
  apply not_congr
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hv := pointTranslation_apply (-x) 0
    rw [add_zero] at hv
    rw [← hv]
    change (pointTranslation (-x)).left _ = _
    refine (congrArg (fun z => (pointTranslation (-x)).left z) ht).trans ?_
    change (pointTranslation x ≫ pointTranslation (-x)).left y = y
    rw [translation_cancel]
    rfl
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change _ = ((-x).toMul ≫ pointTranslation x).left t
    rw [pointTranslation_apply, add_neg_cancel]

end Q484.HeightFull
#print axioms Q484.HeightFull.actionPolarAwayTranslate

