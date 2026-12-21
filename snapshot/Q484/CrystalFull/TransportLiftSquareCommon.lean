import Q484.CrystalFull.TransportLiftSquareOverlap
namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1800000

theorem transport_common_open (sur : Function.Surjective (algebraMap R S))
    (nil : ∀ z, algebraMap R S z = 0 → IsNilpotent z)
    (W : WeierstrassCurve.Affine R) (f : TraceCurveScalar W S)
    (b : pdInfinityRing W) (e : W.CoordinateRing) (n : ℕ)
    (h : let X := W.map (algebraMap R S)
         traceTransportOverlapMap X (f.infinity b) =
           algebraMap X.CoordinateRing (pdAffineIntersection X) (f.affine e) ^ 3 *
           traceTransportOverlapMap X (traceFrobZ X) ^ n)
    (A : Type u) [CommRing A] [Algebra (pdAffineIntersection W) A]
    [Algebra W.CoordinateRing A] [IsScalarTower W.CoordinateRing (pdAffineIntersection W) A]
    [IsLocalization.Away (traceTransportOverlapMap W b) A] :
    IsLocalization.Away (traceFrobY W * e) A := by
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_localization W
  have hu : IsUnit (traceTransportOverlapMap W (traceFrobZ W)) :=
    IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.root (pdInfinityPolynomial W))
  have hn : IsNilpotent (traceTransportOverlapMap W b -
      algebraMap W.CoordinateRing (pdAffineIntersection W) e ^ 3 *
        traceTransportOverlapMap W (traceFrobZ W) ^ n) := by
    apply transport_overlap_nil sur nil W f
    rw [map_sub,map_mul,map_pow,map_pow,f.right,f.right,f.left,f.z,sub_eq_zero]
    exact h
  letI : IsLocalization.Away (algebraMap W.CoordinateRing (pdAffineIntersection W) e) A :=
    transport_away_nil _ _ _ (hu.pow n) hn
  exact IsLocalization.Away.mul' (pdAffineIntersection W) A (traceFrobY W) e
#print axioms transport_common_open
end Q484.Crystal
