import Mathlib
namespace Q484.Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
theorem longShiftAdd {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) (x y u v U V : K)
    (hne : x + E.b₂/12 ≠ u + E.b₂/12)
    (form :
      let X := x + E.b₂/12
      let Y := 2*y+E.a₁*x+E.a₃
      let Xq := u + E.b₂/12
      let Yq := 2*v+E.a₁*u+E.a₃
      (X-Xq)^2*(U+X+Xq) = (Y-Yq)^2/4 ∧
      (X-Xq)*(V+Y) = (Y-Yq)*(X-U)) :
    let l := E.toAffine.slope x u y v
    let a := E.toAffine.addX x u l
    U = a + E.b₂/12 ∧ V = 2*E.toAffine.addY x u y l + E.a₁*a + E.a₃ := by
  have h : x ≠ u := fun e => hne (by rw [e])
  have hn := sub_ne_zero.mpr h
  dsimp only at form
  rw [add_sub_add_right_eq_sub] at form
  intro l a
  have hl : (x-u)*l = y-v := by
    unfold l
    rw [slope_of_X_ne h,mul_div_cancel₀ _ hn]
  have ex : U = a + E.b₂/12 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    unfold a addX
    simp only [WeierstrassCurve.b₂] at form ⊢
    linear_combination form.1 - ((x-u)*l+(y-v)+E.a₁*(x-u))*hl
  refine ⟨ex,?_⟩
  rw [ex] at form
  apply mul_left_cancel₀ hn
  rw [addY,negAddY,negY]
  change (x-u)*V = (x-u)*(2*(-(l*(a-x)+y)-E.a₁*a-E.a₃)+E.a₁*a+E.a₃)
  linear_combination form.2 + 2*(a-x)*hl
#print axioms longShiftAdd
end Q484.Height
