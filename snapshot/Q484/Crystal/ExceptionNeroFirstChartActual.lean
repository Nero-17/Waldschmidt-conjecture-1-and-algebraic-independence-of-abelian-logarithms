import Q484.Crystal.ExceptionNeroFirstChartRows
import Q484.Crystal.ExceptionNeroFirstOmega
import Q484.Crystal.ExceptionNeroFirstInfinity

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] [Algebra ℚ R] {L M J : Type*}
set_option maxHeartbeats 3200000

theorem neroFirstChartActual (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) L M J)
    (i : L) (j : M) (u : R) (hu : u^3 = 1)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R W.CoordinateRing (P.left.f i y))
    (hx : P.left.f i (traceFrobX W) = algebraMap R W.CoordinateRing u * traceFrobX W)
    (hy : P.left.f i (traceFrobY W) = traceFrobY W) :
    traceAffineRows W W P i j = !![u,0;0,u^2] := by
  have hw := neroFirstOmega W (P.left.f i) u hu h₁ h₂ h₄ hx hy
  refine neroFirstChartRows W P i j u h ?_ ?_
  · rw [hw, algebraMap_smul]
  · rw [pdPull_smul, map_neg, hx, hw, neroFirstXiAffine,
      ← map_pow, algebraMap_smul]

#print axioms neroFirstChartActual
end Q484.Crystal
