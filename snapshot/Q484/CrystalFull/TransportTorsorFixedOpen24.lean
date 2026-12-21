import Q484.CrystalFull.TransportPowerKillLevel

namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true

theorem transport_reference_fixed_open24 {O : Type u} [CommRing O]
    (A : WeierstrassCurve.Affine O)
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n : ℕ)
    (ov : ReferenceOpen A b e d n)
    (R : Type u) [CommRing R] [Algebra O R] :
    let W := A.map (algebraMap O R)
    let B := (traceCurveExtension A R).infinity b
    let C := (traceCurveExtension A R).affine e
    let D := (traceCurveExtension A R).affine d
    ReferenceOpen W B C D n ∧
      IsLocalization.Away (traceFrobY W * C)
        (Localization.Away (traceTransportOverlapMap W B)) := by
  intro W B C D
  obtain ⟨hb, hd, h, _⟩ :=
    transport_open_scalar A (traceCurveExtension A R) b e d n ov.1 ov.2.1 ov.2.2
  exact ⟨⟨hb, hd, h⟩, transport_open_exact W B C n h⟩

#print axioms transport_reference_fixed_open24
end Q484.Crystal
