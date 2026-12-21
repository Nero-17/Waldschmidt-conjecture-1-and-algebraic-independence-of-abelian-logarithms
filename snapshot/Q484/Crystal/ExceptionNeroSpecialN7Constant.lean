import Q484.Crystal.ExceptionNeroSpecialN7Axes

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Crystal.NeroFirstCopy
variable {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]

theorem specialN7Constant
    (point : Subsingleton (F.obj (Opposite.op (𝟙_ (Over (Spec (.of L))))))) :
    (F.map (1 : A ⟶ A).op).hom = 0 := by
  rw [CategoryTheory.Hom.one_def, op_comp, Functor.map_comp, ModuleCat.hom_comp]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  exact (congrArg (F.map (toUnit A).op).hom (point.elim _ 0)).trans (map_zero _)

#print axioms specialN7Constant
end Q484.Crystal.NeroFirstCopy
