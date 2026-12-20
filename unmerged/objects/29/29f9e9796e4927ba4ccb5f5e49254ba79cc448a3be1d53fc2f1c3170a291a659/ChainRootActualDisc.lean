import Q484.SingleCrystal.ChainRootInitialBetti
import Q484.SingleCrystal.ChainNodeArchGridsDegree
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
open Q484.Local
set_option Elab.async false
theorem chainRootActualDisc {K F L : Type} [Field K] [NumberField K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra K ℂ] [Algebra F ℂ] [Algebra L ℂ] [IsScalarTower K F ℂ]
    [IsScalarTower F L ℂ] [DecidableEq L]
    (M : ManyNodeVectorModel K) (g₂ g₃ : K)
    (d : CurveBetti (markedShort g₂ g₃) L)
    (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {C : EllipticChart J} {P : FW.Periods} {Λ quasi : ℤ × ℤ →+ ℂ} {i : I}
    (data : WindowChart C P Λ quasi i (markedShort g₂ g₃) F)
    (u : ∀ x, data.u x = bettiPointCast (bettiComplexEq (markedShort g₂ g₃) F L) (d.exp x))
    (hΛ : d.Λ = D.Λ) (s : C.S = D.S) (x : C.X = D.X) (y : C.Y = D.Y) :
    SlopeDisc D.S D.U₀ D.X D.Y D.ζ ⊤ ∧
    (∀ z, D.S z ≠ 0 → ∃ he, d.exp z = Point.some (D.X z) (D.Y z/2) he) ∧
    SigmaPeriods D.S D.Λ D.quasi ∧
    (∀ z, d.exp z = 0 ↔ ∃ a, D.Λ a = z) ∧
    (∀ z, D.S z = 0 ↔ d.exp z = 0) ∧
    (∀ v, D.S v ≠ 0 → deriv D.Y v = 6 * D.X v ^ 2 - algebraMap K ℂ g₂ / 2) := by
  have exactness (z : ℂ) : d.exp z = 0 ↔ ∃ a, D.Λ a = z := by
    rw [← hΛ]
    exact d.exactness z
  refine ⟨D.disc, ?_, D.h, exactness,
    fun z => (D.hz z).trans ((D.exactness z).trans (exactness z).symm), D.ode⟩
  rw [← s, ← x, ← y]
  intro z hz
  obtain ⟨he, ha⟩ := data.aff z hz
  have he' : (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine.Nonsingular
      (C.X z) (C.Y z/2) := by
    rw [bettiComplexEq (markedShort g₂ g₃) F L]
    exact he
  refine ⟨he', (bettiPointCast (bettiComplexEq (markedShort g₂ g₃) F L)).injective ?_⟩
  exact ((u z).symm.trans ha).trans (bettiPointCast_some _ rfl rfl he' he).symm
#print axioms chainRootActualDisc
end
end Q484.JointCrystal
