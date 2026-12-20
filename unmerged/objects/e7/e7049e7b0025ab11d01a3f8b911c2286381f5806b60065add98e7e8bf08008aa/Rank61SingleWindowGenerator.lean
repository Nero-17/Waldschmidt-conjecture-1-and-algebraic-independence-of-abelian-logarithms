import Q484.HeightFull.Rank61SingleWindowVars
import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.HeightFull.ChosenTowerWindow
import Q484.SignedFull.DirectPsiWindowTowerLetter
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Geometry Q484.JointCrystal.ManyNodeVectorModel CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (M₁ : ManyNodeVectorModel K)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W₁ : WeierstrassCurve.Affine K)
    (φ₁ : M₁.A.pointsOver F → WeierstrassCurve.Affine.Point (W₁.baseChange F))

open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.HeightFull
open scoped Classical
variable [Fintype I]
theorem rank61SingleWindowGenerator (e : Fin d ≃ Col I (PairIndex I)) (root : ZMod N → F) :
    chosenManyGeneratorPoint e (rawWindowBasis M₁ M₁ β₁ β₁)
      (rawWindowCoord M₁ M₁ β₁ β₁ W₁ W₁ φ₁ φ₁) root =
      chosenGeneratorPoint e β₁
        (fun b => ![M₁.value (M₁.pure β₁ b),gridAffineX W₁ (φ₁ b),gridAffineY W₁ (φ₁ b)]) root := by
  funext y j
  rcases j with _ | (⟨i | (l | l),r⟩ | ⟨k,b⟩) <;> rfl

#print axioms rank61SingleWindowGenerator
end
end Q484.Signed.Direct
