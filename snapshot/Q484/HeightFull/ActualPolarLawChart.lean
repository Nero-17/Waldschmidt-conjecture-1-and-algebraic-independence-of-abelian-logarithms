import Q484.HeightFull.ActualPolarLaw
import Q484.HeightFull.ActionPolarRingCubic

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actualPolarLawChart {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b)) :
    ∃ d : Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤),
      (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2) =
        actionPolarParam e b ^ 2 * d ∧ ∃ t, d = actionPolarParam e b * t := by
  let f := (vectorOpenLE C (actionPolarLe e b)).left.appTop
  have h := congrArg f (actionPolarRingCubic e a b he image)
  simp only [map_add,map_mul,map_pow] at h
  have hu := actionPolarUnit e b
  rw [actionPolarDen,map_sub,map_one,map_mul,neg_sq,map_pow] at hu
  obtain ⟨d,hd,t,ht⟩ := actualPolarLawFactor _ _ _ _ h hu
  refine ⟨-d, ?_, t, ?_⟩
  · rw [actionPolarParam,map_neg,map_neg,neg_sq,mul_neg]
    exact congrArg Neg.neg hd
  · rw [actionPolarParam,map_neg,neg_mul]
    exact congrArg Neg.neg ht

#print axioms actualPolarLawChart
end Q484.HeightFull
