import Q484.HeightFull.ActionPolarCoord
import Q484.HeightFull.LineKernel

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Height Q484.Height.IntegralTorus
variable {K : Type} [Field K] {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))}

theorem actionPolarKernelSquare (π : T ⟶ C.variety) (inc : schemeTorus K Unit ⟶ T)
    (sq : IsPullback inc (lineBase _) π (1 : Over.mk (𝟙 _) ⟶ C.variety)) :
    inc ≫ π = 1 ∧ ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y := by
  refine ⟨by rw [sq.w, MonObj.comp_one], ?_⟩
  intro X y hy
  have h : y ≫ π = lineBase X ≫ (1 : Over.mk (𝟙 _) ⟶ C.variety) := by
    rw [MonObj.comp_one, hy]
  refine ⟨sq.lift y (lineBase X) h, sq.lift_fst _ _ _, ?_⟩
  intro z hz
  apply sq.hom_ext
  · exact hz.trans (sq.lift_fst _ _ _).symm
  · exact lineBase_unique _ _

#print axioms actionPolarKernelSquare
end Q484.HeightFull
