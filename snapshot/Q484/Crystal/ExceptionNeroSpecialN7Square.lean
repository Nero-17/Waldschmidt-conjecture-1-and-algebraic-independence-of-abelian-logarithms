import Q484.Rank.ReducedProduct
import Q484.Rank.BaseReduced

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MonoidalCategory

variable {L : Type} [Field L] (A : Over (Spec (.of L)))

theorem specialN7Square [IsAlgClosed L] [AlgebraicGeometry.IsReduced A.left]
    [LocallyOfFiniteType A.hom] : AlgebraicGeometry.IsReduced (A ⊗ A).left :=
  Q484.Rank.reduced_product A

set_option backward.isDefEq.respectTransparency false in
theorem specialN7SquareFinite [LocallyOfFiniteType A.hom] :
    LocallyOfFiniteType (A ⊗ A).hom := by
  change LocallyOfFiniteType (pullback.fst A.hom A.hom ≫ A.hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem specialN7SquareSmooth [Smooth A.hom] :
    AlgebraicGeometry.IsReduced (A ⊗ A).left := by
  letI : Smooth (A ⊗ A).hom := by
    change Smooth (pullback.fst A.hom A.hom ≫ A.hom)
    infer_instance
  exact Q484.Rank.reduced_smooth_scheme (A ⊗ A).hom

#print axioms specialN7Square
#print axioms specialN7SquareFinite
#print axioms specialN7SquareSmooth
end Q484.Crystal.NeroFirstCopy
