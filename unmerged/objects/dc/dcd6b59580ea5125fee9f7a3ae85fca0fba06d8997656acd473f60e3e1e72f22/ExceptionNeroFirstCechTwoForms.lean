import Q484.Crystal.ExceptionNeroFirstChartActual
import Q484.Crystal.ExceptionNeroFirstCechAction

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential MulOpposite
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

theorem firstCechTwoForms {R S H : Type} [Field R] [CharZero R]
    [Ring S] [Algebra ℚ S] [AddCommGroup H] [Module R H] {L M J : Type*}
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) L M J)
    (i : L) (j : M) (z : R) (hz : z^2 = -3)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R W.CoordinateRing (P.left.f i y))
    (hx : P.left.f i (traceFrobX W) = algebraMap R W.CoordinateRing ((z-1)/2) * traceFrobX W)
    (hy : P.left.f i (traceFrobY W) = traceFrobY W)
    (e : (R × R) ≃ₗ[R] H) (p : Sᵐᵒᵖ →+* Module.End R H)
    (hp : Function.Injective p) (ζ : S)
    (nat : ∀ x, (traceTransportBasis W).equiv (e.symm (p (op ζ) (e x))) =
      P.homologyMap i j ((traceTransportBasis W).equiv x))
    (b : Module.Basis (Fin 2) R H) (h0 : b 0 = e (1,0)) (h1 : b 1 = e (0,1)) :
    p (op ζ) (b 0) = ((z-1)/2) • b 0 ∧ p (op ζ) (b 1) = ((z-1)/2)^2 • b 1 := by
  let u := (z-1)/2
  have hu : u^3 = 1 := by unfold u; linear_combination (z-3) * hz / 8
  have rows := neroFirstChartActual W P i j u hu h₁ h₂ h₄ h hx hy
  let T := traceAffineCoords W W P i j
  have t0 : T (1,0) = (u,0) := Prod.ext (congrArg (fun A => A 0 0) rows)
    (congrArg (fun A => A 0 1) rows)
  have t1 : T (0,1) = (0,u^2) := Prod.ext (congrArg (fun A => A 1 0) rows)
    (congrArg (fun A => A 1 1) rows)
  have eq (x : R × R) : p (op ζ) (e x) = e (T x) := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply (traceTransportBasis W).equiv.injective
    rw [nat]
    simp [T,traceAffineCoords]
  rw [h0,h1,eq,eq,t0,t1,← map_smul,← map_smul]
  simp [u]

#print axioms firstCechTwoForms
end Q484.Crystal.NeroFirstCopy
