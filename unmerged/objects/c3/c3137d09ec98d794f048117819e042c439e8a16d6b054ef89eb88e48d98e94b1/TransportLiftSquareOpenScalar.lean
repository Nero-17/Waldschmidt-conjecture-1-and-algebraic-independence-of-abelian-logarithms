import Q484.CrystalFull.TransportLiftSquareRings
namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1500000

theorem transport_open_exact (W : WeierstrassCurve.Affine R)
    (b : pdInfinityRing W) (e : W.CoordinateRing) (n : ℕ)
    (h : traceTransportOverlapMap W b =
      algebraMap W.CoordinateRing (pdAffineIntersection W) e ^ 3 *
        traceTransportOverlapMap W (traceFrobZ W) ^ n) :
    IsLocalization.Away (traceFrobY W * e)
      (Localization.Away (traceTransportOverlapMap W b)) := by
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_localization W
  let A := Localization.Away (traceTransportOverlapMap W b)
  have hu : IsUnit (traceTransportOverlapMap W (traceFrobZ W)) :=
    IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.root (pdInfinityPolynomial W))
  letI : IsLocalization.Away (algebraMap W.CoordinateRing (pdAffineIntersection W) e) A :=
    transport_away_nil (traceTransportOverlapMap W b) _ _ (hu.pow n)
      (by rw [h,sub_self]; exact ⟨1,pow_one _⟩)
  exact IsLocalization.Away.mul' (pdAffineIntersection W) A (traceFrobY W) e

theorem transport_open_scalar (W : WeierstrassCurve.Affine R) (f : TraceCurveScalar W S)
    (b : pdInfinityRing W) (e d : W.CoordinateRing) (n : ℕ)
    (hb : IsCoprime (traceFrobZ W) b) (hd : IsCoprime (traceFrobY W * e) d)
    (h : traceTransportOverlapMap W b =
      algebraMap W.CoordinateRing (pdAffineIntersection W) e ^ 3 *
        traceTransportOverlapMap W (traceFrobZ W) ^ n) :
    let E := W.map (algebraMap R S)
    IsCoprime (traceFrobZ E) (f.infinity b) ∧
    IsCoprime (traceFrobY E * f.affine e) (f.affine d) ∧
    traceTransportOverlapMap E (f.infinity b) =
      algebraMap E.CoordinateRing (pdAffineIntersection E) (f.affine e) ^ 3 *
        traceTransportOverlapMap E (traceFrobZ E) ^ n ∧
    IsLocalization.Away (traceFrobY E * f.affine e)
      (Localization.Away (traceTransportOverlapMap E (f.infinity b))) := by
  intro E
  have h1 := hb.map f.infinity.toRingHom
  have h2 := hd.map f.affine.toRingHom
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] at h1 h2
  rw [f.z] at h1
  rw [map_mul,f.y] at h2
  have h3 := congrArg f.both h
  rw [map_mul,map_pow,map_pow,f.left,f.right,f.right,f.z] at h3
  exact ⟨h1,h2,h3,transport_open_exact E _ _ n h3⟩
#print axioms transport_open_scalar
end Q484.Crystal


