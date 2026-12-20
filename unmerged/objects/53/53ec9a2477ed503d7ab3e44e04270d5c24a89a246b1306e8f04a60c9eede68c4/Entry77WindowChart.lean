import Q484.SingleCrystal.ChainWindowChart
import Q484.Katz.Entry77PureDescend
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
noncomputable def entry77WindowChart {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [DecidableEq D] [Algebra K D] [Algebra D ℂ]
    {M : ManyNodeVectorModel K} {g₂ g₃ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (betti : CurveBetti (markedShort g₂ g₃) D)
    (chart : EllipticChart J) (P : FW.Periods) (Λ quasi : ℤ × ℤ →+ ℂ) (i : I)
    (hS : chart.S = data.S) (hX : chart.X = data.X) (hY : chart.Y = data.Y) (hz : chart.ζ = data.ζ)
    (hp : P = data.periods) (hl : Λ = betti.Λ) (hb : betti.Λ = data.Λ) (hq : quasi = data.quasi)
    (wp : data.X = FW.wp data.periods) (dlmf : MarkedArchClassical.DlmfZetaPrime) (compact : FW.RainerCompact data.periods)
    (aff : ∀ z, data.S z ≠ 0 → ∃ he, betti.exp z = Point.some (data.X z) (data.Y z/2) he)
    (hs : ∀ j, chart.s i j = -2 * chart.X (chart.q i j) / chart.Y (chart.q i j)) :
    WindowChart chart P Λ quasi i (markedShort g₂ g₃) D where
  fwData := by
    rw [hp,hl,hb,hq]
    exact data.chartWindowFW chart hS hX wp hY hz dlmf compact i
  aux := data.U₀
  disc := by rw [hS,hX,hY,hz]; exact data.disc
  u := betti.exp
  aff := by rw [hS,hX,hY]; exact aff
  zeroes := by
    intro z
    rw [hS,data.hz,data.exactness,betti.exactness,hb]
  hs := hs
  exactness := by rw [hl]; exact betti.exactness
  onto := betti.hexp
#print axioms entry77WindowChart
end Q484.Katz
