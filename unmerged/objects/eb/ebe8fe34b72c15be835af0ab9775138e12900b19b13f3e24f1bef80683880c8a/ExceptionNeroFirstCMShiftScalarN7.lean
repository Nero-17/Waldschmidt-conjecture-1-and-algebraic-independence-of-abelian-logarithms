import Q484.Crystal.ExceptionNeroFirstCMShiftSemilinearN7
import Q484.Crystal.TraceTransportAffineRows

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 9800000
set_option backward.isDefEq.respectTransparency true

theorem firstCMScalarAux {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (W : WeierstrassCurve.Affine O) [W.IsElliptic] (V : WeierstrassCurve.Affine R) [V.IsElliptic]
    (e : W.map (algebraMap O R) = V)
    (a : W.CoordinateRing →ₐ[O] V.CoordinateRing)
    (b : pdInfinityRing W →ₐ[O] pdInfinityRing V)
    (d : pdAffineIntersection W →ₐ[O] pdAffineIntersection V)
    (da : ∀ x, d (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap V.CoordinateRing (pdAffineIntersection V) (a x))
    (db : ∀ x, d (traceTransportOverlapMap W x) = traceTransportOverlapMap V (b x))
    (ax : a (traceFrobX W) = traceFrobX V) (ay : a (traceFrobY W) = traceFrobY V)
    (bt : b (traceFrobT W) = traceFrobT V) (bz : b (traceFrobZ W) = traceFrobZ V) (x : O × O) :
    traceScalarHomologyOfMaps R a b d da db ((traceTransportBasis W).equiv x) =
      (traceTransportBasis V).equiv (algebraMap O R x.1,algebraMap O R x.2) := by
  subst V
  let F : TraceCurveScalar W R := ⟨a,b,d,ax,ay,bt,bz,da,db⟩
  obtain ⟨dx,dy,dt,dz,eta⟩ := Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  obtain ⟨dx',dy',dt',dz',eta'⟩ := Classical.choose_spec (trace_transport_long_basis (W.map (algebraMap O R)) (trace_transport_curve_gap _))
  exact trace_basis_scalar_curve F (traceTransportBasis W) (traceTransportBasis (W.map (algebraMap O R))) dx dy dt dz eta dx' dy' dt' dz' eta' x

theorem firstCMShiftScalarN7 {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O R z = u) :
    let W := firstCMCurve z
    let V := firstCMCurve u
    let P := Classical.choose (firstCMShiftReal z hz)
    let Q := Classical.choose (firstCMShiftReal u hu)
    (traceAffineRows W W P () ()).map (algebraMap O R) = traceAffineRows V V Q () () := by
  intro W V P Q
  obtain ⟨a,b,d,da,db,ax,ay,bt,bz,nat⟩ := firstCMShiftSemilinear z hz u hu eq
  have e : W.map (algebraMap O R) = V := by
    rw [WeierstrassCurve.ext_iff]
    simp [W,V,firstCMCurve,eq]
  have sc := firstCMScalarAux W V e a b d da db ax ay bt bz
  apply traceTransportRowMatrix_map
  intro x
  apply (traceTransportBasis V).equiv.injective
  rw [← sc (traceAffineCoords W W P () () x)]
  simp only [traceAffineCoords, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← sc x]
  exact nat _

#print axioms firstCMScalarAux
#print axioms firstCMShiftScalarN7
end Q484.Crystal.NeroFirstCopy
