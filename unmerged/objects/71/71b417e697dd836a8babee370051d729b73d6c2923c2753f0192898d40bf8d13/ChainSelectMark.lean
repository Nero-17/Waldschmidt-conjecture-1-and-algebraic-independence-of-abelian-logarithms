import Q484.SingleCrystal.ChainSigmaSectionCast
import Q484.JointCrystal.CurvePureTower
namespace Q484.JointCrystal
open Q484.HeightFull WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra
variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [Algebra K D]
    [Algebra D ℂ] [IsScalarTower K D ℂ] [DecidableEq D]
    (M : ManyNodeVectorModel K) {g₂ g₃ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point)
    (b : M.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D))
    (d : CurveBetti (markedShort g₂ g₃) D)
    (law : ∀ z, d.exp z = u (data.projC z))
    (cast : ∀ a, u (restrictPoints M.A.variety (fieldTowerArrow K D ℂ) a) =
      complexPointEmbedding (markedShort g₂ g₃) D (b a))

include law cast in
theorem chainSelectMark (P : M.A.points) (z : ℂ)
    (hz : data.projC z = restrictPoints M.A.variety (fieldPointArrow K ℂ) P) :
    complexPointEmbedding (markedShort g₂ g₃) D
      (b (restrictPoints M.A.variety (fieldPointArrow K D) P)) = d.exp z := by
  rw [← cast,law,hz]
  apply congrArg u
  apply Additive.toMul.injective
  change fieldTowerArrow K D ℂ ≫ fieldPointArrow K D ≫ P.toMul = fieldPointArrow K ℂ ≫ P.toMul
  rw [← Category.assoc,fieldTowerArrow_comp]

include law cast in
theorem chainSelectMarkMul (P : M.A.points) (z : ℂ)
    (hz : data.projC z = restrictPoints M.A.variety (fieldPointArrow K ℂ) P) (m : ℤ) :
    complexPointEmbedding (markedShort g₂ g₃) D
      (b (restrictPoints M.A.variety (fieldPointArrow K D) (m • P))) = d.exp ((m : ℂ) * z) := by
  apply chainSelectMark M data u b d law cast
  rw [← zsmul_eq_mul,map_zsmul,hz,map_zsmul]

#print axioms chainSelectMark
#print axioms chainSelectMarkMul
end Q484.JointCrystal
