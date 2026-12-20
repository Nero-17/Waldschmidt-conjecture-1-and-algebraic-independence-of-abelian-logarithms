import Q484.CrystalFull.TransportTorsorOpen23

namespace Q484.CrystalFull
open Q484.Crystal PrimeSpectrum
universe u
set_option maxHeartbeats 8500000

theorem torsorOpenRings23 {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (W : WeierstrassCurve.Affine R)
    (sur : Function.Surjective (algebraMap R T))
    (nil : ∀ z, algebraMap R T z = 0 → IsNilpotent z) :
    let X := W.map (algebraMap R T)
    let f := traceCurveExtension W T
    ∀ (B : pdInfinityRing X) (E : X.CoordinateRing) (n : ℕ),
      IsCoprime (traceFrobZ X) B →
      traceTransportOverlapMap X B =
        algebraMap X.CoordinateRing (pdAffineIntersection X) E ^ 3 *
          traceTransportOverlapMap X (traceFrobZ X) ^ n →
      ∀ U V : Set (PrimeSpectrum X.CoordinateRing), IsOpen U → IsOpen V →
      (∀ P : PrimeSpectrum X.CoordinateRing, traceFrobY X * E ∈ P.asIdeal → P ∈ U ∧ P ∈ V) →
      ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing),
        f.infinity b = B ∧ f.affine e = E ∧
        (basicOpen (f.affine d) : Set (PrimeSpectrum X.CoordinateRing)) ⊆ U ∩ V ∧
        IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
    ∃ (V J U H : Type u) (_ : CommRing V) (_ : CommRing J) (_ : CommRing U) (_ : CommRing H)
   (_ : Algebra R V) (_ : Algebra R J) (_ : Algebra R U) (_ : Algebra R H)
   (_ : Algebra W.CoordinateRing J) (_ : Algebra (pdInfinityRing W) J) (_ : Algebra V J)
   (_ : Algebra (pdAffineIntersection W) J) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower R V J) (_ : IsScalarTower R W.CoordinateRing J) (_ : IsScalarTower R (pdInfinityRing W) J) (_ : IsScalarTower R (pdAffineIntersection W) J) (_ : IsScalarTower R (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) J)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J) (_ : IsScalarTower (pdInfinityRing W) V J)
   (_ : Algebra V H) (_ : Algebra W.CoordinateRing H) (_ : Algebra U H) (_ : Algebra J H) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower R V H) (_ : IsScalarTower R W.CoordinateRing H) (_ : IsScalarTower R U H)
   (_ : IsScalarTower R J H) (_ : IsScalarTower R W.CoordinateRing U)
   (_ : IsScalarTower V J H) (_ : IsScalarTower W.CoordinateRing J H) (_ : IsScalarTower W.CoordinateRing U H)
   (_ : IsLocalization.Away (traceFrobZ W * b) J) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J) (_ : IsLocalization.Away (traceFrobY W * e) J) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * e)) H) (_ : IsLocalization.Away b V) (_ : IsLocalization.Away d U) , IsLocalization.Away ((traceFrobY W * e)*d) H := by
  intro X f B E n hB hEq O P hu hv cover
  obtain ⟨b,e,d,hb,he,hsub,hz,hc,hj,_⟩ := torsorOpen23 W sur nil B E n hB hEq O P hu hv cover
  refine ⟨b,e,d,hb,he,hsub,hz,hc,?_⟩
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower W
  let V := Localization.Away b
  let J := Localization.Away (traceTransportOverlapMap W b)
  let U := Localization.Away d
  let H := Localization.Away (algebraMap W.CoordinateRing J d)
  letI : IsLocalization.Away (traceFrobY W * e) J := hj
  obtain ⟨a,z,i1,i2,i3,i4,j1,j2,j3,j4⟩ := transport_double_rings W b e d hj
  letI : Algebra V J := a
  letI : Algebra U H := z
  refine ⟨V,J,U,H,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
#print axioms torsorOpenRings23
end Q484.CrystalFull
