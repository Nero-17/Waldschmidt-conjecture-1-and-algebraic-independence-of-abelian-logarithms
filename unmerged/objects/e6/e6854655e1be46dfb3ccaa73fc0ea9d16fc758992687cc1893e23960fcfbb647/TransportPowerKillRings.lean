import Q484.CrystalFull.TransportLiftSquareOpenScalar
namespace Q484.Crystal
universe u
set_option maxHeartbeats 4800000
theorem transport_reference_rings {k : Type u} [CommRing k] (W : WeierstrassCurve.Affine k)
    (B : pdInfinityRing W) (e d : W.CoordinateRing)
    (hj : IsLocalization.Away (traceFrobY W * e) (Localization.Away (traceTransportOverlapMap W B))) :
    ∃ (V JW U S : Type u) (_ : CommRing V) (_ : CommRing JW) (_ : CommRing U) (_ : CommRing S)
   (_ : Algebra k V) (_ : Algebra k JW) (_ : Algebra k U) (_ : Algebra k S)
   (_ : Algebra W.CoordinateRing JW) (_ : Algebra (pdInfinityRing W) JW) (_ : Algebra V JW)
   (_ : Algebra (pdAffineIntersection W) JW) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower k V JW) (_ : IsScalarTower k W.CoordinateRing JW) (_ : IsScalarTower k (pdInfinityRing W) JW) (_ : IsScalarTower k (pdAffineIntersection W) JW) (_ : IsScalarTower k (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW) (_ : IsScalarTower (pdInfinityRing W) V JW)
   (_ : Algebra V S) (_ : Algebra W.CoordinateRing S) (_ : Algebra U S) (_ : Algebra JW S) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower k V S) (_ : IsScalarTower k W.CoordinateRing S) (_ : IsScalarTower k U S)
   (_ : IsScalarTower k JW S) (_ : IsScalarTower k W.CoordinateRing U)
   (_ : IsScalarTower V JW S) (_ : IsScalarTower W.CoordinateRing JW S) (_ : IsScalarTower W.CoordinateRing U S)
   (_ : IsLocalization.Away (traceFrobZ W * B) JW) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) JW) (_ : IsLocalization.Away (traceFrobY W * e) JW) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * e)) S) (_ : IsLocalization.Away B V) (_ : IsLocalization.Away d U) (_ : IsLocalization.Away ((traceFrobY W * e)*d) S), True := by
  let V := Localization.Away B
  let JW := Localization.Away (traceTransportOverlapMap W B)
  let U := Localization.Away d
  let S := Localization.Away (algebraMap W.CoordinateRing JW d)
  obtain ⟨a,z,i1,i2,i3,i4,j1,j2,j3,j4⟩ := transport_double_rings W B e d hj
  letI : Algebra V JW := a
  letI : Algebra U S := z
  refine ⟨V,JW,U,S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,trivial⟩

#print axioms transport_reference_rings
end Q484.Crystal
