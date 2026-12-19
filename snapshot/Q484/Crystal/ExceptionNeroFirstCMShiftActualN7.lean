import Q484.Crystal.ExceptionNeroFirstCMShiftRowsN7
import Q484.Crystal.ExceptionNeroFirstCMShiftOmegaN7
import Q484.Crystal.ExceptionNeroFirstCMShiftDerivativeN7
namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftActual {R H : Type} [Field R] [CharZero R]
    [AddCommGroup H] [Module R H] {L M J : Type*}
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) L M J)
    (i : L) (j : M) (π u : R) (hp : π ≠ 0) (hu : u^3=1) (hr : π^2*u=1-u)
    (h₁ : W.a₁=0) (h₂ : π^2*W.a₂= -3) (h₄ : π^4*W.a₄=3)
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R W.CoordinateRing (P.left.f i y))
    (hx : P.left.f i (traceFrobX W) = algebraMap R W.CoordinateRing u * (traceFrobX W+1))
    (hy : P.left.f i (traceFrobY W) = traceFrobY W)
    (e : (R × R) ≃ₗ[R] H) (T : Module.End R H)
    (nat : ∀ x, (traceTransportBasis W).equiv (e.symm (T (e x))) =
      P.homologyMap i j ((traceTransportBasis W).equiv x)) :
    T (π⁻¹ • e (1,0)) = u • (π⁻¹ • e (1,0)) ∧
    T (π⁻¹ • e (1,0) + π • e (0,1)) = u^2 • (π⁻¹ • e (1,0) + π • e (0,1)) := by
  have hw := neroFirstCMShiftOmega W (P.left.f i) u h₁ hx hy
    (firstCMShiftDerivative π u _ _ hp hu hr h₂ h₄ (traceFrobX W))
  have rows : traceAffineRows W W P i j = !![u,0;-(u*u),u^2] := by
    refine neroFirstCMShiftRows W P i j u h (by rw [hw,algebraMap_smul]) ?_
    rw [pdPull_smul,map_neg,hx,hw,← algebraMap_smul W.CoordinateRing (-(u*u)),
      ← algebraMap_smul W.CoordinateRing (u^2),← mul_smul,← mul_smul,← add_smul]
    simp only [map_neg,map_mul,map_pow]
    congr 1
    ring
  let C := traceAffineCoords W W P i j
  have eq (x : R × R) : T (e x) = e (C x) := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply (traceTransportBasis W).equiv.injective
    rw [nat]
    simp [C,traceAffineCoords]
  have t0 : C (1,0) = (u,0) := Prod.ext (congrArg (fun A => A 0 0) rows)
    (congrArg (fun A => A 0 1) rows)
  have t1 : C (0,1) = (-(u*u),u^2) := Prod.ext (congrArg (fun A => A 1 0) rows)
    (congrArg (fun A => A 1 1) rows)
  apply firstCMNatural π u hp hr T
  · rw [eq,t0,← map_smul]
    simp
  · rw [eq,t1,← map_smul,← map_smul,← map_add]
    simp
#print axioms firstCMShiftActual
end Q484.Crystal.NeroFirstCopy