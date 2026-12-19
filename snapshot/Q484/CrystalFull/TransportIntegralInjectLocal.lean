import Q484.CrystalFull.TransportIntegralInjectAway
namespace Q484.Crystal
variable {R B L U : Type*} [CommRing R] [CommRing B] [Field L] [Algebra R B] [Algebra R L]
  [CommRing U] [Algebra R U] [Algebra B U]
theorem transport_integral_local_injective (d : B) [IsLocalization.Away d U]
    (f : U →ₐ[R] L) (i : B →ₐ[R] L) (hi : Function.Injective i)
    (he : ∀ a, f (algebraMap B U a) = i a) : Function.Injective f := by
  intro a b hab
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) (a-b)
  change (a-b)*algebraMap B U s.val = algebraMap B U p at hs
  have e := congrArg f hs
  rw [map_mul,map_sub,hab,sub_self,zero_mul,he] at e
  have z : p = 0 := hi (e.symm.trans (map_zero _).symm)
  rw [z,map_zero] at hs
  exact sub_eq_zero.mp ((IsLocalization.map_units U s).mul_right_cancel
    (hs.trans (zero_mul _).symm))
#print axioms transport_integral_local_injective
end Q484.Crystal
