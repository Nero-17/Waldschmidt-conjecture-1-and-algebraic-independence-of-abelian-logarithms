import Q484.Unnumbered.OmegaRepN6
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable (E : AbelianVariety ℚ) {L : Type} [Field L] [CharZero L] [Algebra Ω L]
set_option maxHeartbeats 900000
theorem omegaForget_injectiveN6 :
    Function.Injective (omegaForget E (L := L)) := by
  intro x y h
  have h' := congrArg (fun z : E.pointsOver L => z.toMul.left) h
  change 𝟙 _ ≫ x.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
    𝟙 _ ≫ y.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) at h'
  rw [Category.id_comp,Category.id_comp] at h'
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h'
  · exact (Over.w x.toMul).trans (Over.w y.toMul).symm

theorem omegaRep_separateN6 (c : CubicRepresentatives E)
    (x y : (powerBaseObject E).pointsOver L)
    (h : (c.rep L (omegaForget E x)).val ≈ (c.rep L (omegaForget E y)).val) :
    x = y := omegaForget_injectiveN6 E (c.separate L _ _ h)

#print axioms omegaRep_separateN6
end
end Q484.Unnumbered

