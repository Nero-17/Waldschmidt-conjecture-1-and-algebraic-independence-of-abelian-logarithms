import JPackFlexAffine
namespace Q484.N28
open Q484.Katz WeierstrassCurve.Affine
variable {K : Type*} [NormedField K] [CharZero K]

noncomputable def longAffineEquiv (u r s t : K) (hu : u ≠ 0) : (K × K) ≃ (K × K) where
  toFun p := (u^2*p.1+r,u^3*p.2+s*u^2*p.1+t)
  invFun p := ((p.1-r)/u^2,(p.2-s*(p.1-r)-t)/u^3)
  left_inv := by
    rintro ⟨X,Y⟩
    apply Prod.ext <;> dsimp <;> field_simp [hu] <;> ring
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp <;> field_simp [hu] <;> ring

set_option maxHeartbeats 1500000 in
theorem flexEquation (a r s t u z X Y : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0) :
    (entry77AffineCurve (flexCenter s u) (flexDirection r u) a z).toAffine.Equation X Y ↔
      (u^3*Y+s*u^2*X+t)^2 = (u^2*X+r)*(u^2*X+r-1)*(u^2*X+r-z) := by
  rw [flex_affine_eq a r s t u z ht hst hs hu hu0,equation_iff]
  conv_rhs =>
    rw [← sub_eq_zero,mul_comm s (u^2),longChange u r s t z X Y hu0,
      mul_eq_zero,or_iff_right (pow_ne_zero 6 hu0),sub_eq_zero]

end Q484.N28
