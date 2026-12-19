import Q484.CrystalFull.TransportLiftSquareCurve
import Q484.CrystalFull.TransportLiftSquareBall
import Q484.Crystal.TraceTransportCanonical

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1200000

theorem transport_lift_pair (sur : Function.Surjective (algebraMap R S))
    (nil : ∀ z, algebraMap R S z = 0 → IsNilpotent z)
    (W : WeierstrassCurve.Affine R)
    (b : pdInfinityRing (W.map (algebraMap R S)))
    (e d : (W.map (algebraMap R S)).CoordinateRing)
    (hb : IsCoprime (traceFrobZ (W.map (algebraMap R S))) b)
    (hd : IsCoprime (traceFrobY (W.map (algebraMap R S)) * e) d) :
    let f := traceCurveExtension W S
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      f.infinity B = b ∧ f.affine E = e ∧ f.affine D = d ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D := by
  intro f
  obtain ⟨⟨s,h⟩,⟨t,g⟩⟩ := transport_curve_nil sur nil W f
  obtain ⟨B,rfl⟩ := t b
  obtain ⟨E,rfl⟩ := s e
  obtain ⟨D,rfl⟩ := s d
  refine ⟨B,E,D,rfl,rfl,rfl,transport_lift_coprime f.infinity.toRingHom t g _ _ ?_,
    transport_lift_coprime f.affine.toRingHom s h _ _ ?_⟩
  · change IsCoprime (f.infinity (traceFrobZ W)) _
    rw [f.z]
    exact hb
  · change IsCoprime (f.affine (traceFrobY W * E)) _
    rw [map_mul,f.y]
    exact hd

#print axioms transport_lift_pair
end Q484.Crystal
