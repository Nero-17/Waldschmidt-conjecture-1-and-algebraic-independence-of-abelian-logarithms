import Q484.Crystal.ExceptionNeroFirstCechTwoForms
import Q484.Crystal.ExceptionNeroFirstTwoForms

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential MulOpposite Polynomial
set_option maxHeartbeats 3200000

theorem firstCechProjection {R S H : Type} [Field R] [CharZero R]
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
    ∃ cl : R[X] →ₗ[R] H, b 0 = cl 1 ∧ b 1 = cl (-X) ∧
      ∀ q : R[X], p (op ζ) (cl q) =
        cl (q.comp (C ((z-1)/2) * X) * derivative (C ((z-1)/2) * X)) := by
  obtain ⟨hw,hξ⟩ := firstCechTwoForms W P i j z hz h₁ h₂ h₄ h hx hy e p hp ζ nat b h0 h1
  exact firstTwoForms b (p (op ζ)) ((z-1)/2) hw hξ

#print axioms firstCechProjection
end Q484.Crystal.NeroFirstCopy
