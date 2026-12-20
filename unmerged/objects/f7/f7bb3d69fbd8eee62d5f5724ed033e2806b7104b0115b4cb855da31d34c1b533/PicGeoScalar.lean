import Q484.HeightFull.PicGeoFiber
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem picGeoFiber_smul (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R)
    (r : R) (u : M →ₗ[R] N) :
    picGeoFiber e b c (r • u) = e r • picGeoFiber e b c u := by
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := (b.toEquiv.trans e.toEquiv).surjective x
  change picGeoFiber e b c (r • u) (e (b w)) = e r • picGeoFiber e b c u (e (b w))
  rw [picGeoFiber_apply, picGeoFiber_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul, map_mul, smul_eq_mul]

theorem picGeoFiber_symm_smul (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R)
    (r : S) (v : S →ₗ[S] S) :
    (picGeoFiber e b c).symm (r • v) = e.symm r • (picGeoFiber e b c).symm v := by
  apply (picGeoFiber e b c).injective
  rw [Equiv.apply_symm_apply, picGeoFiber_smul, RingEquiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem picGeoScalar {D : Type} (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R)
    (rep : (M →ₗ[R] N) ≃ D) (r : S) (v : S →ₗ[S] S) :
    ((picGeoFiber e b c).symm.trans rep) (r • v) =
      rep (e.symm r • (picGeoFiber e b c).symm v) :=
  congrArg rep (picGeoFiber_symm_smul e b c r v)

#print axioms picGeoScalar
end Q484.HeightFull
