import Q484.HeightFull.ActionKernelGroup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false

theorem actionMilneKernel {K : Type} [Field K] {T B : Over (Spec (.of K))}
    [GrpObj T] [GrpObj B] (π : T ⟶ B)
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (inc : schemeTorus K Unit ⟶ T)
    [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1) :
    ∃ rigid : schemeTorus K Unit ≅ pullback π (1 : Over.mk (𝟙 _) ⟶ B),
      actionKernelIncl π rigid = inc ∧
      IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from actionKernelIncl π rigid) := by
  have h : actionKernelIncl π sq.isoPullback = inc := sq.isoPullback_hom_fst
  refine ⟨sq.isoPullback,h,?_⟩
  rw [h]
  exact hinc

#print axioms actionMilneKernel
end Q484.Height
