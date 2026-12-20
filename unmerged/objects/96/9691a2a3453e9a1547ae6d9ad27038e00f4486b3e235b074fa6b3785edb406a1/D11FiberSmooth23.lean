import Q484.Rank.ReducedSmooth
import Q484.Rank.ReducedField
import Q484.Spread.GroupExtensionPoints

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

set_option backward.isDefEq.respectTransparency false in
theorem d11FiberSmooth23 (X : Over (Spec (.of ℚ))) [GrpObj X]
    [AlgebraicGeometry.IsReduced X.left] [LocallyOfFiniteType X.hom] :
    Smooth (pullback.snd X.hom (fieldSpecMap ℚ Ω)) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let Y := (Over.pullback (fieldSpecMap ℚ Ω)).obj X
  letI : AlgebraicGeometry.IsReduced Y.left := reduced_field_pullback X.hom Ω
  letI : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType (pullback.snd X.hom (fieldSpecMap ℚ Ω))
    infer_instance
  exact reduced_group_smooth ((Over.pullback (fieldSpecMap ℚ Ω)).obj X)

#print axioms d11FiberSmooth23
end Q484.Rank
