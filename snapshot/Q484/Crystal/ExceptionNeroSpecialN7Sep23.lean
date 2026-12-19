import Q484.Crystal.ExceptionNeroSpecialN7SectionComp23

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy

theorem specialN7Sep23 {B : Scheme} {R T η : Over B}
    (generic : η ⟶ R) [IsDominant generic.left]
    [AlgebraicGeometry.IsReduced R.left] [IsSeparated T.hom] :
    Function.Injective (fun t : R ⟶ T => generic ≫ t) := by
  intro f g h
  apply Over.OverMorphism.ext
  have e : generic.left ≫ f.left = generic.left ≫ g.left :=
    congrArg (fun t : η ⟶ T => t.left) h
  exact ext_of_isDominant_of_isSeparated T.hom
    ((Over.w f).trans (Over.w g).symm) generic.left e

#print axioms specialN7Sep23
end Q484.Crystal.NeroFirstCopy
