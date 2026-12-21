import Q484.HeightFull.ActionBostSelect

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (W : WeierstrassCurve.Affine K)
    [GrpObj (vectorCubic W.a₄ W.a₆)] [IsCommMonObj (vectorCubic W.a₄ W.a₆)]
    [Smooth (vectorCubic W.a₄ W.a₆).hom] [GeometricallyConnected (vectorCubic W.a₄ W.a₆).hom]
local notation "C₀" => ((W.baseChange K).baseChange ℂ).toProjective

/-- The archimedean input gives the dimension before any extension is selected. -/
theorem actualBostDimensionN7 [(C₀).IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    let A := vectorCubicAbelianClassical W.a₄ W.a₆ (vectorCubicConnected W.a₄ W.a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding W.a₄ W.a₆
    VectorArchInput (A:=A) e W → Module.finrank K (lieSpace A.variety A.origin) = 1 := by
  intro A e r
  obtain ⟨_,_,build⟩ := actionCubicExtension (F:=K) W h₁ h₂ h₃
  exact (build r.coord).1

#print axioms actualBostDimensionN7
end Q484.HeightFull
