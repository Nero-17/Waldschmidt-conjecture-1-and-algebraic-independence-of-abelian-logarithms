import Q484.HeightFull.PicGeoIso
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

noncomputable def picGeoScalarHom (e : R ≃+* S) :
    (R →ₗ[R] R) ≃ (S →ₗ[S] S) where
  toFun u := LinearMap.mul S S (e (u 1))
  invFun u := LinearMap.mul R R (e.symm (u 1))
  left_inv u := by
    ext
    simp
  right_inv u := by
    ext
    simp

noncomputable def picGeoFiber (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R) :
    (M →ₗ[R] N) ≃ (S →ₗ[S] S) :=
  (LinearEquiv.arrowCongr b c).toEquiv.trans (picGeoScalarHom e)

theorem picGeoFiber_apply (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R)
    (u : M →ₗ[R] N) (x : M) :
    picGeoFiber e b c u (e (b x)) = e (c (u x)) := by
  change e (c (u (b.symm 1))) * e (b x) = _
  rw [mul_comm, ← map_mul]
  have h : b x • b.symm 1 = x := by
    apply b.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [← smul_eq_mul, ← map_smul, ← map_smul, h]

theorem picGeoFiber_zero (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R) :
    picGeoFiber e b c 0 = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (b.toEquiv.trans e.toEquiv).surjective x
  change picGeoFiber e b c 0 (e (b v)) = 0
  rw [picGeoFiber_apply]
  simp

theorem picGeoFiber_comp (e : R ≃+* S) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R)
    (d : P ≃ₗ[R] R) (u : M →ₗ[R] N) (v : N →ₗ[R] P) :
    picGeoFiber e b d (v.comp u) = (picGeoFiber e c d v).comp (picGeoFiber e b c u) := by
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := (b.toEquiv.trans e.toEquiv).surjective x
  change picGeoFiber e b d (v.comp u) (e (b w)) = picGeoFiber e c d v (picGeoFiber e b c u (e (b w)))
  rw [picGeoFiber_apply, picGeoFiber_apply, picGeoFiber_apply]
  rfl

noncomputable def picGeoComplexRing : Γ(Spec (.of ℂ), ⊤) ≃+* ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
#print axioms picGeoFiber_comp
#print axioms picGeoFiber_zero
#print axioms picGeoFiber_apply
end Q484.HeightFull
