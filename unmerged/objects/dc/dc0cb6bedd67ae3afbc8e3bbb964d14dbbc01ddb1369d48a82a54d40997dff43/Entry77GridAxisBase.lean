import Q484.Katz.Entry77GridModelPair
import Q484.Katz.Entry77GridShortCoeffs
import Q484.Katz.Entry77GridCountTower
import Q484.Katz.Entry77GridNonzero
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.Height Q484.Height.MarkedProjection Q484.Signed.Direct
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F K R : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    [NormedField K] [CharZero K] [Field R] [DecidableEq R]
    [Algebra F ℂ] [Algebra F K] [IsScalarTower L F ℂ] [CharZero F] [DecidableEq F]
    {N : ℕ} [NeZero N]
variable {D : WeierstrassCurve R}
set_option quotPrecheck false
local notation "ShortE" E:arg => markedShort ((E).c₄/12) ((E).c₆/216)
structure Entry77GridReadout (L F : Type) [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [Algebra L F] [Algebra F ℂ] [DecidableEq F] (E : WeierstrassCurve L) where
  M : ManyNodeVectorModel L
  deg : M.E.degree = 1
  data : MarkedArchClassical M.E M.e M.s M.c (E.c₄/12)
  inj : Function.Injective data.Λ
  orient : 0 < (data.periods.a / data.periods.b).im
  wp : data.X = FW.wp data.periods
  hz : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z
  aff : M.A.pointsOver F ≃+ ((ShortE E).baseChange F).Point
  vC : ℂ →+ (((ShortE E).baseChange F).baseChange ℂ).Point
  sur : Function.Surjective vC
  ker : ∀ z, vC z = 0 ↔ ∃ a, data.Λ a = z
  chart : ∀ z, data.S z ≠ 0 → ∃ h, vC z = .some (data.X z) (data.Y z/2) h

def entry77GridAxisBase (E : WeierstrassCurve L) [E.IsElliptic]
    (a : Entry77GridReadout L F E)
    (ha : Nat.card (killedBy N ((ShortE E).baseChange F).Point) = N^2)
    (U : WeierstrassCurve K) [U.IsElliptic]
    (coeff : Entry77GridShortCoeffs E (algebraMap F K) U)
    (f : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → K) (law : JetModelSlopeLaw D U f b) :
    Entry77GridAxis L F K D N :=
  ⟨a.M,a.deg,E.c₄/12,a.data,a.inj,a.orient,a.wp,a.hz,ShortE E,a.aff,ha,U,f,b,law,
    a.vC,a.sur,a.ker,a.chart,inferInstance,entry77GridShortBase (F:=F) (K:=K) E,
    coeff.1,coeff.2.1,coeff.2.2.1,coeff.2.2.2.1,coeff.2.2.2.2⟩

open Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
theorem entry77GridAxisCount {Ω : Type} [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    (E : Option Unit → WeierstrassCurve L)
    (betti : ∀ i, CurveBetti (ShortE (E i)) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField L Ω) [Normal L M] [DecidableEq M]
    (ρ : (M ≃ₐ[L] M) →* CoordinateAut (Q484.CrystalFull.Letter Unit) N)
    (decode : ∀ (g : Ω ≃ₐ[L] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t)) (i : Option Unit) :
    Nat.card (killedBy N ((ShortE (E i)).baseChange M).Point) = N^2 :=
  entry77GridCountTower (W:=fun j => ShortE (E j)) betti N M ρ decode i

theorem entry77GridAxisCard (a : Entry77GridAxis L F K D N)
    (hc : Nat.card (killedBy N a.U.toAffine.Point) = N^2) :
    Nat.card {P : D.toAffine.Point // N • P = 0} = N^2 :=
  entry77GridCardTransfer a.f hc
#print axioms entry77GridAxisBase
#print axioms entry77GridAxisCount
#print axioms entry77GridAxisCard
end
end Q484.Katz
