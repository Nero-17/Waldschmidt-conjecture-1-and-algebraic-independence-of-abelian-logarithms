import Q484.HeightFull.ActionKernel
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IntegralTorus
open scoped CategoryTheory.MonObj CategoryTheory.Obj
variable {K : Type} [Field K] {S B : Over (Spec (.of K))} [GrpObj S] [GrpObj B]
    (f : S ⟶ B) (e : schemeTorus K Unit ≅ pullback f (1 : Over.mk (𝟙 _) ⟶ B))

theorem actionKernelUniversal :
    Mono (actionKernelIncl f e) ∧ actionKernelIncl f e ≫ f = 1 ∧
    ∀ U (a : U ⟶ S), a ≫ f = 1 → ∃! b, b ≫ actionKernelIncl f e = a := by
  have sq := actionKernel_pullback f e
  have hm : Mono (actionKernelIncl f e) := by
    constructor
    intro U a b h
    exact sq.hom_ext h (lineBase_unique _ _)
  refine ⟨hm,sq.w.trans (MonObj.comp_one _),?_⟩
  intro U a h
  have hc : a ≫ f = lineBase U ≫ (1 : Over.mk (𝟙 _) ⟶ B) := by rw [h,MonObj.comp_one]
  refine ⟨sq.lift a (lineBase U) hc,sq.lift_fst _ _ _,?_⟩
  intro b hb
  apply (cancel_mono (actionKernelIncl f e)).mp
  rw [hb,sq.lift_fst]

#print axioms actionKernelUniversal
end Q484.Height
