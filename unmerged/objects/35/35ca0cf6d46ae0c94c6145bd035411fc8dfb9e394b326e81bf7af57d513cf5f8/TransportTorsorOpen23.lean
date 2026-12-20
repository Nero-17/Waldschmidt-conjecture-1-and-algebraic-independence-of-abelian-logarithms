import Q484.CrystalFull.TransportTorsorSubordinate22
import Q484.CrystalFull.TransportVerticalOpenLift22

namespace Q484.CrystalFull
open Q484.Crystal PrimeSpectrum
universe u
set_option maxHeartbeats 4200000

theorem torsorOpen23 {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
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
        IsLocalization.Away (traceFrobY W * e)
          (Localization.Away (traceTransportOverlapMap W b)) ∧
        IsLocalization.Away (traceFrobZ W * b)
          (Localization.Away (traceTransportOverlapMap W b)) := by
  intro X f B E n hB hEq U V hu hv cover
  obtain ⟨s,hd,hs⟩ := torsorSubordinate22 (traceFrobY X * E) U V hu hv cover
  obtain ⟨b,e,d,hb,he,hD,hz,hc,hj⟩ :=
    transport_vertical_open_lift22 W sur nil B E _ n hB hd hEq
  refine ⟨b,e,d,hb,he,?_,hz,hc,hj,?_⟩
  · rw [hD]
    exact hs
  · letI := trace_transport_overlap_localization W
    exact IsLocalization.Away.mul' (pdAffineIntersection W)
      (Localization.Away (traceTransportOverlapMap W b)) (traceFrobZ W) b

#print axioms torsorOpen23
end Q484.CrystalFull
