import Q484.Katz.Entry77WindowChart
import Q484.SingleCrystal.ChainWindowTowerChart
open CategoryTheory Q484.Readout
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Q484.SingleCrystal Q484.Mixed Q484.Height.SigmaPeriods

open Q484.Height.ComplexFactor Q484.HeightFull.MarkedArchClassical
attribute [local instance] modeLabelsFintype
noncomputable section
variable (I : Type) [IsEmpty I] [LinearOrder I] [Fintype I]
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
local notation "Lab" => Labels (upperMarks (I:=I))

def entry77Source {M : ManyNodeVectorModel K} {g₂ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (hz : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (wp : data.X = FW.wp data.periods) (orient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods) :
    WindowTowerSource Lab (M.A.pointsOver ℂ) := by
  haveI : ∀ i, IsEmpty (Lab i) := by
    rintro (i|a)
    · exact isEmptyElim i
    · exact inferInstanceAs (IsEmpty Empty)
  let chart := data.markedChart (J:=Lab) (fun _ _ => 0) (fun _ j => isEmptyElim j)
      (fun _ j => isEmptyElim j) (fun _ j => isEmptyElim j) hz
  exact windowTowerSource data chart rfl rfl rfl rfl wp orient legendre dlmf compact

def entry77FourAxes {M₀ M₁ : ManyNodeVectorModel K} {g₀ g₁ : K}
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c g₀)
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₁)
    (hz₀ : ∀ z, D₀.S z ≠ 0 → HasDerivAt D₀.ζ (-D₀.X z) z)
    (hz₁ : ∀ z, D₁.S z ≠ 0 → HasDerivAt D₁.ζ (-D₁.X z) z)
    (wp₀ : D₀.X = FW.wp D₀.periods) (wp₁ : D₁.X = FW.wp D₁.periods)
    (orient₀ : 0 < (D₀.periods.a / D₀.periods.b).im)
    (orient₁ : 0 < (D₁.periods.a / D₁.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
    (compact₀ : FW.RainerCompact D₀.periods) (compact₁ : FW.RainerCompact D₁.periods) :
    WindowTowerChart (M₀.A.pointsOver ℂ × M₁.A.pointsOver ℂ) I :=
  chainWindowTowerChart (entry77Source I (M:=M₀) D₀ hz₀ wp₀ orient₀ legendre dlmf compact₀)
    (entry77Source I (M:=M₁) D₁ hz₁ wp₁ orient₁ legendre dlmf compact₁)
    (fun _ => (0 : ℤ)) linearIndependent_empty_type (fun _ => 0) (fun i => isEmptyElim i)

#print axioms entry77FourAxes
end
end Q484.Katz
