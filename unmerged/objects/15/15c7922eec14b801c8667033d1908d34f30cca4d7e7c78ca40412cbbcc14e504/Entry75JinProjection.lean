import Q484.JointCrystal.Entry75JinGround
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.JointCrystal.Entry75JinSelection
import Q484.SingleCrystal.ChainRootBettiGround
namespace Q484.JointCrystal
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

theorem entry75JinProjection [IsGalois K D] (S : Entry75JinSelection g₂ g₃ D jin)
    {I : Type} [Fintype I] {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (f : I → (G ⟶ S.M.A.variety)) [∀ i, IsMonHom (f i)]
    (ind : LinearIndependent ℤ (fun i => markedGroundMap (f i) R))
    (n : ℤ) (hn : n ≠ 0) :
    ∃ P : I → (markedShort g₂ g₃).Point, LinearIndependent ℤ P ∧
      (fun i => S.b (mapFieldPoints (f i) (restrictPoints G (fieldPointArrow K D) (n • R)))) =
        fun i => weierstrassBasePoint (markedShort g₂ g₃) D (P i) := by
  obtain ⟨b,inj,h⟩ := entry75JinGround g₂ g₃ D jin S
  refine ⟨fun i => b (markedGroundMap (f i) (n • R)),?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have eq := Fintype.linearIndependent_iff.mp ind (fun j => a j * n) (by
      apply inj
      simpa only [map_sum,map_zsmul,map_zero,mul_smul] using ha) i
    exact (mul_eq_zero.mp eq).resolve_right hn
  · funext i
    rw [← markedOrbitNatural,h]
    rfl
#print axioms entry75JinProjection
end Q484.JointCrystal
