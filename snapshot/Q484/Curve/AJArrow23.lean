import Q484.Curve.AJClosed23

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Spread
set_option backward.isDefEq.respectTransparency false

/-- The arrow on the chosen geometric curve is uniquely determined by
its projection to the rational Jacobian. -/
theorem ajArrow23 (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (J : AbelianVariety ℚ) (X : Over (Spec (.of ℚ))) (a : X ⟶ J.variety)
    (ha : IsClosedImmersion a.left)
    (C : Over (Spec (.of F)))
    (e : C ≅ (Over.pullback (fieldSpecMap ℚ F)).obj X) :
    ∃ f : C ⟶ (modelBaseObject J F).variety,
      IsClosedImmersion f.left ∧
      f.left ≫ pullback.fst J.variety.hom (fieldSpecMap ℚ F) =
        e.hom.left ≫ pullback.fst X.hom (fieldSpecMap ℚ F) ≫ a.left ∧
      ∀ g : C ⟶ (modelBaseObject J F).variety,
        g.left ≫ pullback.fst J.variety.hom (fieldSpecMap ℚ F) =
          e.hom.left ≫ pullback.fst X.hom (fieldSpecMap ℚ F) ≫ a.left → g = f := by
  let f : C ⟶ (modelBaseObject J F).variety :=
    e.hom ≫ (Over.pullback (fieldSpecMap ℚ F)).map a
  have h : f.left ≫ pullback.fst J.variety.hom (fieldSpecMap ℚ F) =
      e.hom.left ≫ pullback.fst X.hom (fieldSpecMap ℚ F) ≫ a.left := by
    change (e.hom.left ≫ ((Over.pullback (fieldSpecMap ℚ F)).map a).left) ≫ _ = _
    rw [Category.assoc, (baseChangeSquare (fieldSpecMap ℚ F) a).w]
  refine ⟨f, ajClosed23 F J X a ha C e f rfl, h, ?_⟩
  intro g hg
  apply Over.OverMorphism.ext
  apply pullback.hom_ext (f := J.variety.hom) (g := fieldSpecMap ℚ F)
  · exact hg.trans h.symm
  · exact (Over.w g).trans (Over.w f).symm

#print axioms ajArrow23
end Q484.Curve
