import Q484.Crystal.TraceTransportAffineRows
import Q484.Crystal.TraceLaurentOrigin

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3200000

theorem specialN7Eta23 {k : Type} [Field k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] :
    let B := traceTransportBasis W
    let z := B.vector (0,1)
    curveCechForms k W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      (B.equiv (0,1)) =
      (cechBoundaries (kahlerTotalD k W.CoordinateRing (pdInfinityRing W)
        (pdAffineIntersection W)) _ (kahlerTotalSquare k W.CoordinateRing
          (pdInfinityRing W) (pdAffineIntersection W))).mkQ z ∧
    z.val.1.1 = (-traceFrobX W) • traceAffineOmega W ∧
    algebraMap W.CoordinateRing W.FunctionField (-traceFrobX W) = -traceGenericX W := by
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_basis_forms_equiv]
    <;> rfl
  · simpa only [zero_smul, one_smul, zero_add] using trace_affine_basis_vector W (0,1)
  · rw [map_neg]
    <;> rfl

#print axioms specialN7Eta23
end Q484.Crystal.NeroFirstCopy
