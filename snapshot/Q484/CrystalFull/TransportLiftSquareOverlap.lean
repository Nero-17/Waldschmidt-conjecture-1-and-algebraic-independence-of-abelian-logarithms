import Q484.CrystalFull.TransportLiftSquarePair
import Q484.CrystalFull.TransportLiftSquareAway
import Q484.Crystal.TraceTransportOverlapLocalization
namespace Q484.Crystal
universe u
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
set_option maxHeartbeats 1300000

theorem transport_local_nil [Algebra R A] [Algebra S B] (x : R) (y : S)
    [IsLocalization.Away x A] [IsLocalization.Away y B]
    (f : R →+* S) (g : A →+* B) (hx : f x = y)
    (hc : ∀ a, g (algebraMap R A a) = algebraMap S B (f a))
    (nil : ∀ z, f z = 0 → IsNilpotent z) (z : A) (hz : g z = 0) : IsNilpotent z := by
  obtain ⟨⟨b,⟨_,n,rfl⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers x) z
  change z * algebraMap R A (x^n) = algebraMap R A b at hb
  have h := congrArg g hb
  rw [map_mul,hz,zero_mul,hc] at h
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers y) B).mp
    (show algebraMap S B (f b) = algebraMap S B 0 by rw [map_zero,h])
  change y^m * f b = y^m * 0 at hm
  rw [mul_zero] at hm
  have he := (nil (x^m*b) (by rw [map_mul,map_pow,hx,hm])).map (algebraMap R A)
  rw [map_mul,← hb,map_pow,map_pow,mul_left_comm,← pow_add] at he
  obtain ⟨k,hk⟩ := he
  rw [mul_pow] at hk
  exact ⟨k,(((IsLocalization.Away.algebraMap_isUnit x (S:=A)).pow (m+n)).pow k).mul_right_cancel
    (by rw [hk,zero_mul])⟩

theorem transport_overlap_nil [Algebra R S]
    (sur : Function.Surjective (algebraMap R S))
    (nil : ∀ z, algebraMap R S z = 0 → IsNilpotent z)
    (W : WeierstrassCurve.Affine R) (f : TraceCurveScalar W S)
    (z : pdAffineIntersection W) (hz : f.both z = 0) : IsNilpotent z :=
  transport_local_nil (traceFrobY W) (traceFrobY (W.map (algebraMap R S)))
    f.affine.toRingHom f.both.toRingHom f.y f.left (transport_curve_nil sur nil W f).1.2 z hz
#print axioms transport_overlap_nil
end Q484.Crystal
