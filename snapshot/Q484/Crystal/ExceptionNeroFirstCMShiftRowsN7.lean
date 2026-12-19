import Q484.Crystal.TraceTransportAffineRows
import Q484.Crystal.TraceTransportAffineIndependent

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] [Algebra ℚ R] {L M J : Type*}
set_option maxHeartbeats 3200000

theorem neroFirstCMShiftRows (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) L M J)
    (i : L) (j : M) (u : R)
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R W.CoordinateRing (P.left.f i y))
    (hw : pdPull (P.left.f i) (traceAffineOmega W) = u • traceAffineOmega W)
    (hx : pdPull (P.left.f i) ((-traceFrobX W) • traceAffineOmega W) =
      (-(u*u)) • traceAffineOmega W + u^2 • ((-traceFrobX W) • traceAffineOmega W)) :
    traceAffineRows W W P i j = !![u,0;-(u*u),u^2] := by
  obtain ⟨a,b,ha,hb⟩ := trace_transport_affine_rows_pull W W P i j h
  rw [hw] at ha
  rw [hx] at hb
  have row (c d x y : R) (z : W.CoordinateRing)
      (e : (c • traceAffineOmega W + d • ((-traceFrobX W) • traceAffineOmega W)) -
        (x • traceAffineOmega W + y • ((-traceFrobX W) • traceAffineOmega W)) =
        D R W.CoordinateRing z) : x = c ∧ y = d := by
    have eq := trace_transport_affine_independent W (c-x) (d-y) z (by
      rw [sub_smul, sub_smul, ← e]
      abel)
    exact ⟨(sub_eq_zero.mp eq.1).symm,(sub_eq_zero.mp eq.2).symm⟩
  have r := row u 0 (traceAffineRows W W P i j 0 0) (traceAffineRows W W P i j 0 1) a
    (by rw [zero_smul,add_zero]; exact ha)
  have s := row (-(u*u)) (u^2) (traceAffineRows W W P i j 1 0) (traceAffineRows W W P i j 1 1) b
    hb
  ext k l
  fin_cases k <;> fin_cases l
  · exact r.1
  · exact r.2
  · exact s.1
  · exact s.2

#print axioms neroFirstCMShiftRows
end Q484.Crystal
