import Q484.HeightFull.PicGeoIso
namespace Q484.HeightFull
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [AddCommGroup Q]
  [Module R P] [Module R Q]
noncomputable def picGeoScale (b : P ≃ₗ[R] R) (c : Q ≃ₗ[R] R) :
    R ≃ (P →ₗ[R] Q) where
  toFun r := c.symm.toLinearMap.comp (r • b.toLinearMap)
  invFun g := c (g (b.symm 1))
  left_inv r := by simp
  right_inv g := by
    ext x
    have h : b x • b.symm 1 = x := by
      apply b.injective
      simp
    apply c.injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.smul_apply,
      LinearEquiv.apply_symm_apply,smul_eq_mul]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul,h]
theorem picGeoScale_eval (b : P ≃ₗ[R] R) (c : Q ≃ₗ[R] R) (r : R) :
    picGeoScale b c r (b.symm 1) = c.symm r := by simp [picGeoScale]
theorem picGeoScale_zero (b : P ≃ₗ[R] R) (c : Q ≃ₗ[R] R) :
    picGeoScale b c 0 = 0 := by ext; simp [picGeoScale]
#print axioms picGeoScale
end Q484.HeightFull
