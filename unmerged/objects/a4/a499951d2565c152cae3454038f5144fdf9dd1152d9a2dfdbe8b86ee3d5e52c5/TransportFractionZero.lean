import Q484.CrystalFull.TransportFractionAway
namespace Q484.Crystal
universe u
variable {B C U V : Type u} [CommRing B] [CommRing C] [CommRing U] [CommRing V]
  [Algebra B U] [Algebra C V]
theorem transport_fraction_zero (d : B) (e : C) [IsLocalization.Away d U]
    [IsLocalization.Away e V] (f : B →+* C) (g : U →+* V)
    (hd : f d = e) (hc : ∀ x, g (algebraMap B U x) = algebraMap C V (f x))
    (z : U) (hz : g z = 0) :
    ∃ (n : ℕ) (b : B), z * algebraMap B U (d ^ n) = algebraMap B U b ∧ f b = 0 := by
  obtain ⟨⟨b,⟨_,n,rfl⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers d) z
  change z * algebraMap B U (d ^ n) = algebraMap B U b at hb
  have h := congrArg g hb
  rw [map_mul,hz,zero_mul,hc] at h
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers e) V).mp
    (show algebraMap C V (f b) = algebraMap C V 0 by rw [map_zero,h])
  change e ^ m * f b = e ^ m * 0 at hm
  rw [mul_zero] at hm
  refine ⟨n+m,d^m*b,?_,by rw [map_mul,map_pow,hd,hm]⟩
  rw [pow_add,map_mul,← mul_assoc,hb,map_mul,mul_comm]
#print axioms transport_fraction_zero
end Q484.Crystal
