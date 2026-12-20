import Q484.SingleCrystal.WindowBernardiChoice
import Q484.SingleCrystal.WindowIntegral
import Q484.SignedDirection.Rational

namespace Q484.JointCrystal.WindowBernardiChoice
open Q484.Signed Q484.Rank Q484.Height
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {W : WeierstrassCurve.Affine ℤ} {K : Type} [Field K] [CharZero K]
    {logUnit : Kˣ →* Multiplicative K} (choice : WindowBernardiChoice W K logUnit)
local notation "MW" => (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (W.baseChange ℚ))

def Q : MW →ₗ[ℚ] K :=
  mordellLog choice.q (AlgHom.id ℚ K)

def T : MW →ₗ[ℚ] MW →ₗ[ℚ] K :=
  mordellHeight choice.normalized (AlgHom.id ℚ K)

theorem hs : ∀ x y, choice.T x y = choice.T y x :=
  mordellHeight_symm choice.normalized (AlgHom.id ℚ K)

theorem hQ (x : BernardiRationalPoints W) :
    choice.Q (windowBernardiIncl (W.baseChange ℚ) (windowIntegralEquiv W) x) = choice.q x :=
  mordellLog_apply choice.q (AlgHom.id ℚ K) x

theorem hT (x : BernardiRationalPoints W) :
    choice.T (windowBernardiIncl (W.baseChange ℚ) (windowIntegralEquiv W) x)
      (windowBernardiIncl (W.baseChange ℚ) (windowIntegralEquiv W) x) = choice.height x :=
  (mordellHeight_apply choice.normalized (AlgHom.id ℚ K) x x).trans
    (bernardiPolarHom_diag choice.normalized x)

#print axioms hs
#print axioms hQ
#print axioms hT
end
end Q484.JointCrystal.WindowBernardiChoice
