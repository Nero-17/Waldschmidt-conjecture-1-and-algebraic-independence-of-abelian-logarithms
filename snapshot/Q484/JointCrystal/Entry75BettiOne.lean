import Q484.JointCrystal.Entry75BettiComparison
import Q484.CrystalFull.TransportVerticalActionTransfer

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
open scoped TensorProduct

theorem entry75BettiOne {F H : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [DecidableEq F] [IsAlgClosed F] [AddCommGroup H] [Module ℚ H]
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (U : Bool × Bool → MvPolynomial Bool F) (graph : represents E U α)
    (u : Module.End ℚ H)
    (cmp : (ℂ ⊗[F] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ))
    [DecidableEq E.toAffine.FunctionField] (B : TraceAtlas E.toAffine)
    (q : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (D : Module.End F (transportH1 E)) (ev : tracePullEval B α q)
    (act : transportCohomRealizes E E q D)
    (nat : ∀ z, cmp (D.baseChange ℂ z) = (cmp z).comp u) :
    ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u := by
  intro inst atlas pull G hp hG
  have same := transport_vertical_atlas_unique E atlas B α U graph pull q hp ev
  subst pull
  rw [transport_cohom_unique E E hG act]
  exact nat

#print axioms entry75BettiOne
end Q484.JointCrystal
