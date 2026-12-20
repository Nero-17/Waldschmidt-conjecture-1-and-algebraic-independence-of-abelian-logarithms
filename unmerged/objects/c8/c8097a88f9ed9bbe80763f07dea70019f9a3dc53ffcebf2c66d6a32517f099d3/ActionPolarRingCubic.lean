import Q484.HeightFull.VectorPlaneEquation
import Q484.HeightFull.VectorCubicValue

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actionPolarRingCubic {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom) (image : Set.range e = ↑(vectorCubicSet a b)) :
    vectorOpenPivotRatio e 2 = (vectorOpenPivotRatio e 0)^3 +
      algebraMap K _ a * vectorOpenPivotRatio e 0 * (vectorOpenPivotRatio e 2)^2 +
      algebraMap K _ b * (vectorOpenPivotRatio e 2)^3 := by
  have eq := vectorPlaneEquation e he a b (by
    intro y hy
    have hv := vectorCubicValue (A := C) (F := ℂ) e he a b image y 1 hy
    have hd : pivotRatios e 1 y hy 1 = 1 := by
      unfold pivotRatios
      rw [ratio_diag,map_one,map_one,map_one]
    simp only [vectorCubicForm,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,hd] at hv
    dsimp only
    linear_combination -hv)
  dsimp only at eq
  rw [← vectorOpenRatioEq, ← vectorOpenRatioEq] at eq
  change (-vectorOpenPivotRatio e 2) * (1 - algebraMap K _ a * (-vectorOpenPivotRatio e 0) * (-vectorOpenPivotRatio e 2) - algebraMap K _ b * (-vectorOpenPivotRatio e 2)^2) = (-vectorOpenPivotRatio e 0)^3 at eq
  linear_combination -eq

#print axioms actionPolarRingCubic
end Q484.HeightFull
