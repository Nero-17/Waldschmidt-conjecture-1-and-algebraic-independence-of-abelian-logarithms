import Q484.HeightFull.PicGeoFiber
namespace Q484.HeightFull
variable {R : Type} [CommRing R]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem picGeoFiber_eval (e : R ≃+* ℂ) (b : M ≃ₗ[R] R) (c : N ≃ₗ[R] R)
    (s t : ℂ) (u : M →ₗ[R] N) (g : ℂ →ₗ[ℂ] ℂ)
    (h : g s = e (c (u (b.symm 1))) * t) (v : M) :
    g (e (b v) * s) = e (c (u v)) * t := by
  have hv := picGeoFiber_apply e b c u v
  change e (c (u (b.symm 1))) * e (b v) = e (c (u v)) at hv
  rw [← smul_eq_mul, map_smul, smul_eq_mul, h, ← mul_assoc, mul_comm (e (b v)), hv]

#print axioms picGeoFiber_eval
end Q484.HeightFull
