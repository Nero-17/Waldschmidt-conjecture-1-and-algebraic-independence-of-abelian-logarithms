import Q484.CrystalFull.TransportIntegralInjectRoot
import Q484.CrystalFull.TransportIntegralInjectRange
namespace Q484.Crystal
variable {R B L : Type*} [CommRing R] [CommRing B] [Field L] [Algebra R B] [Algebra R L]
theorem transport_integral_away (i : B →ₐ[R] L) (hi : Function.Injective i)
    (d : B) (hd : i d ≠ 0) (U : Type*) [CommRing U] [Algebra R U] [Algebra B U]
    [IsScalarTower R B U] [IsLocalization.Away d U] :
    ∃ f : U →ₐ[R] L, Function.Injective f ∧ ∀ a, f (algebraMap B U a) = i a := by
  let f : U →ₐ[R] L := IsLocalization.Away.liftAlgHom _ (isUnit_iff_ne_zero.mpr hd)
  have he (a : B) : f (algebraMap B U a) = i a := by simp [f]
  refine ⟨f,?_,he⟩
  intro a b hab
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) (a-b)
  change (a-b)*algebraMap B U s.val = algebraMap B U p at hs
  have e := congrArg f hs
  rw [map_mul,map_sub,hab,sub_self,zero_mul,he] at e
  have z : p = 0 := hi (e.symm.trans (map_zero _).symm)
  rw [z,map_zero] at hs
  exact sub_eq_zero.mp ((IsLocalization.map_units U s).mul_right_cancel
    (hs.trans (zero_mul _).symm))
#print axioms transport_integral_away
end Q484.Crystal
