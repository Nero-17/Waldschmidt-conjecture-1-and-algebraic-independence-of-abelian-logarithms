import Q484.Rank.D11FiberSmooth23
import Q484.Spread.Fpqc

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

theorem d11SmoothDown23 (X : Over (Spec (.of ℚ))) [GrpObj X]
    [AlgebraicGeometry.IsReduced X.left] [LocallyOfFiniteType X.hom] :
    Smooth X.hom :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (IsPullback.of_hasPullback X.hom (fieldSpecMap ℚ (AlgebraicClosure ℚ))).flip
    (Q484.Spread.Model.field_fpqc ℚ (AlgebraicClosure ℚ)) (d11FiberSmooth23 X)

#print axioms d11SmoothDown23
end Q484.Rank
