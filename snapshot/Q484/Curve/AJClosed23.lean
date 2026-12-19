import Q484.Curve.SectionTwelveFourClosed
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Spread Q484.Geometry Q484.Local Q484.Rank

/-- Transport the rational Abel–Jacobi closed immersion to a chosen
geometric curve model. The comparison must identify the actual arrows. -/
theorem ajClosed23 (F : Type) [Field F] [CharZero F]
    (J : AbelianVariety ℚ) (X : Over (Spec (.of ℚ))) (a : X ⟶ J.variety)
    (ha : IsClosedImmersion a.left)
    (C : Over (Spec (.of F)))
    (e : C ≅ (Over.pullback (fieldSpecMap ℚ F)).obj X)
    (f : C ⟶ (Over.pullback (fieldSpecMap ℚ F)).obj J.variety)
    (hf : e.hom ≫ (Over.pullback (fieldSpecMap ℚ F)).map a = f) :
    IsClosedImmersion f.left := by
  subst f
  letI : IsClosedImmersion ((Over.pullback (fieldSpecMap ℚ F)).map a).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (Q484.Spread.baseChangeSquare (fieldSpecMap ℚ F) a).flip ha
  letI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  rw [Over.comp_left]
  infer_instance

#print axioms ajClosed23
end Q484.Curve
