import Q484.CrystalFull.TransportLiftSquareOpenLevel
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2600000

theorem transport_vertical_open_lift22 {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (W : WeierstrassCurve.Affine R)
    (sur : Function.Surjective (algebraMap R T))
    (nil : ∀ z, algebraMap R T z = 0 → IsNilpotent z) :
    let X := W.map (algebraMap R T)
    let f := traceCurveExtension W T
    ∀ (B : pdInfinityRing X) (E D : X.CoordinateRing) (n : ℕ),
      IsCoprime (traceFrobZ X) B →
      IsCoprime (traceFrobY X * E) D →
      traceTransportOverlapMap X B =
        algebraMap X.CoordinateRing (pdAffineIntersection X) E ^ 3 *
          traceTransportOverlapMap X (traceFrobZ X) ^ n →
      ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing),
        f.infinity b = B ∧ f.affine e = E ∧ f.affine d = D ∧
        IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
        IsLocalization.Away (traceFrobY W * e)
          (Localization.Away (traceTransportOverlapMap W b)) := by
  intro X f B E D n hB hD hEq
  obtain ⟨⟨sa,_⟩,⟨si,_⟩⟩ := transport_curve_nil sur nil W f
  obtain ⟨b,hb⟩ := si B
  obtain ⟨e,he⟩ := sa E
  obtain ⟨d,hd⟩ := sa D
  refine ⟨b,e,d,hb,he,hd,transport_open_level W sur nil b e d n ?_⟩
  subst B
  subst E
  subst D
  exact ⟨hB,hD,hEq⟩

#print axioms transport_vertical_open_lift22
end Q484.Crystal
