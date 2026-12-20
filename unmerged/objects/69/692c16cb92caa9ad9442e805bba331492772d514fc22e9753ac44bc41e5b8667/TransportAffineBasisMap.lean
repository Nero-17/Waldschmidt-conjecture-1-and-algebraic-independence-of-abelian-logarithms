import Q484.Crystal.TraceTransportAffineRows

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]

set_option maxHeartbeats 3000000 in
theorem transport_affine_basis_map (S : Type u) [CommRing S] [Algebra R S] :
    traceScalarDifferentialOfMap S (traceCurveExtension W S).affine (traceAffineOmega W) =
      traceAffineOmega (W.map (algebraMap R S)) ∧
    traceScalarDifferentialOfMap S (traceCurveExtension W S).affine
      ((-traceFrobX W) • traceAffineOmega W) =
      (-traceFrobX (W.map (algebraMap R S))) • traceAffineOmega (W.map (algebraMap R S)) := by
  obtain ⟨dx,dy,_⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  obtain ⟨dx',dy',_⟩ :=
    Classical.choose_spec (trace_transport_long_basis (W.map (algebraMap R S))
      (trace_transport_curve_gap _))
  have h := trace_basis_scalar_u (traceCurveExtension W S) (traceAffineOmega W)
    (traceAffineOmega (W.map (algebraMap R S))) dx dy dx' dy'
  refine ⟨h,?_⟩
  rw [traceScalarDifferentialOfMap_smul,map_neg,(traceCurveExtension W S).x,h]

theorem transport_affine_vector_map (S : Type u) [CommRing S] [Algebra R S] (p : R × R) :
    traceScalarDifferentialOfMap S (traceCurveExtension W S).affine
      ((traceTransportBasis W).vector p).val.1.1 =
    ((traceTransportBasis (W.map (algebraMap R S))).vector
      (algebraMap R S p.1,algebraMap R S p.2)).val.1.1 := by
  obtain ⟨hw,he⟩ := transport_affine_basis_map W S
  rw [trace_affine_basis_vector,trace_affine_basis_vector,map_add,map_smulₛₗ,map_smulₛₗ,hw,he]

#print axioms transport_affine_basis_map
#print axioms transport_affine_vector_map
end Q484.Crystal
