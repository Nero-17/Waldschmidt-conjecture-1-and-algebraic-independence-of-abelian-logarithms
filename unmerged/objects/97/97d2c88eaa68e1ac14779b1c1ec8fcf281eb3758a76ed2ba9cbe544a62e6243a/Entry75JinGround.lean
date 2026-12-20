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

theorem entry75JinGround [IsGalois K D] (S : Entry75JinSelection g₂ g₃ D jin) :
    ∃ f : S.M.A.points →+ (markedShort g₂ g₃).Point, Function.Injective f ∧
      ∀ y, S.b (restrictPoints S.M.A.variety (fieldPointArrow K D) y) =
        abscissaPoint (markedShort g₂ g₃) (algebraMap K D) (f y) :=
  chainRootBettiGround (markedShort g₂ g₃) S.M.A.variety S.b S.hb

#print axioms entry75JinGround
end Q484.JointCrystal
