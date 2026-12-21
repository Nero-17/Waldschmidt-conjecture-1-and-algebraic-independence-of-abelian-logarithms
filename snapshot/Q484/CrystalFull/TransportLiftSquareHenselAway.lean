import Q484.CrystalFull.TransportLiftSquareOverlap
import Q484.CrystalFull.TransportPowerKillNatural
namespace Q484.Crystal
universe u
variable {R A B U V : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing U] [CommRing V]
    [Algebra R A] [Algebra R B] [Algebra R U] [Algebra R V] [Algebra A U] [Algebra B V]
    [IsScalarTower R A U] [IsScalarTower R B V]
set_option maxHeartbeats 1000000

theorem transport_hensel_away (f : A →ₐ[R] B) (sur : Function.Surjective f)
    (nil : ∀ z, f z = 0 → IsNilpotent z) (d : A) (e : B) (he : f d = e)
    [IsLocalization.Away d U] [IsLocalization.Away e V] :
    ∃ a : U →ₐ[R] V, Function.Surjective a ∧ (∀ z, a z = 0 → IsNilpotent z) ∧
      ∀ z, a (algebraMap A U z) = algebraMap B V (f z) := by
  let g := (IsScalarTower.toAlgHom R B V).comp f
  have unit : IsUnit (g d) := by
    change IsUnit (algebraMap B V (f d))
    rw [he]
    exact IsLocalization.Away.algebraMap_isUnit _
  let a : U →ₐ[R] V := IsLocalization.Away.liftAlgHom d (f:=g) unit
  have ha (z : A) : a (algebraMap A U z) = algebraMap B V (f z) :=
    IsLocalization.Away.lift_eq d (S:=U) (g:=g.toRingHom) unit z
  refine ⟨a,?_,transport_local_nil d e f.toRingHom a.toRingHom he ha nil,ha⟩
  intro v
  obtain ⟨⟨b,⟨_,n,rfl⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers e) v
  change v * algebraMap B V (e^n) = algebraMap B V b at hb
  obtain ⟨z,rfl⟩ := sur b
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ((IsLocalization.Away.algebraMap_isUnit d (S:=U)).pow n)
  refine ⟨algebraMap A U z * w,?_⟩
  rw [map_mul,ha,← hb,map_pow,mul_assoc]
  have h := congrArg a hw
  rw [map_mul,map_pow,ha,he,map_one] at h
  rw [h,mul_one]
#print axioms transport_hensel_away
end Q484.Crystal
