import Q484.Rank.ReducedField
import Q484.Rank.ReducedProduct

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MonoidalCategory
local notation "Ω" => AlgebraicClosure ℚ

set_option backward.isDefEq.respectTransparency false in
theorem d11FiberReduced23 (X : Over (Spec (.of ℚ)))
    [AlgebraicGeometry.IsReduced X.left] [LocallyOfFiniteType X.hom] :
    let Y := Over.mk (pullback.snd X.hom (fieldSpecMap ℚ Ω))
    AlgebraicGeometry.IsReduced Y.left ∧ AlgebraicGeometry.IsReduced (Y ⊗ Y).left := by
  letI := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let Y := Over.mk (pullback.snd X.hom (fieldSpecMap ℚ Ω))
  letI : AlgebraicGeometry.IsReduced Y.left := reduced_field_pullback X.hom Ω
  letI : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType (pullback.snd X.hom (fieldSpecMap ℚ Ω))
    infer_instance
  exact ⟨inferInstanceAs (AlgebraicGeometry.IsReduced Y.left), reduced_product Y⟩

#print axioms d11FiberReduced23
end Q484.Rank
