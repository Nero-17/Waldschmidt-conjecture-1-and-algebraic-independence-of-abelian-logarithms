import Mathlib

namespace Q484.Crystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1200000

/-- The affine tangent space in coordinates X,Y,b.  This also handles the
ramification points of the projection to the X-line. -/
theorem transport_tangent_coordinates (A B X Y dX dY db : K)
    (curve : Y^2 = 4*X^3-A*X-B) (smooth : A^3-27*B^2 ≠ 0)
    (tangent : 2*Y*dY = (12*X^2-A)*dX) :
    ∃! u : K × K, dX = Y*u.1 ∧ dY = (6*X^2-A/2)*u.1 ∧ db = X*u.1 + u.2 := by
  have h : Y*dY = (6*X^2-A/2)*dX := by linear_combination tangent / 2
  by_cases hy : Y = 0
  · have hn : 6*X^2-A/2 ≠ 0 := by
      intro hn
      have ha : A = 12*X^2 := by linear_combination -2*hn
      rw [hy,ha] at curve
      have hb : B = -8*X^3 := by linear_combination curve
      apply smooth
      rw [ha,hb]
      ring
    rw [hy,zero_mul] at h
    have hx := (mul_eq_zero.mp h.symm).resolve_left hn
    refine ⟨(dY/(6*X^2-A/2), db-X*(dY/(6*X^2-A/2))),?_,?_⟩
    · refine ⟨by rw [hx,hy,zero_mul],(mul_div_cancel₀ dY hn).symm,?_⟩
      change db = X*(dY/(6*X^2-A/2))+(db-X*(dY/(6*X^2-A/2)))
      ring
    · rintro ⟨v,w⟩ ⟨_,hv,hw⟩
      have e : v = dY/(6*X^2-A/2) := (eq_div_iff hn).mpr ((mul_comm _ _).trans hv.symm)
      refine Prod.ext e ?_
      change w = db-X*(dY/(6*X^2-A/2))
      rw [← e,hw]
      change w = X*v+w-X*v
      ring
  · refine ⟨(dX/Y,db-X*(dX/Y)),?_,?_⟩
    · refine ⟨(mul_div_cancel₀ dX hy).symm,?_,?_⟩
      · change dY = (6*X^2-A/2)*(dX/Y)
        rw [← mul_div_assoc,eq_div_iff hy,mul_comm]
        exact h
      · change db = X*(dX/Y)+(db-X*(dX/Y))
        ring
    · rintro ⟨v,w⟩ ⟨hv,_,hw⟩
      have e : v = dX/Y := (eq_div_iff hy).mpr ((mul_comm _ _).trans hv.symm)
      refine Prod.ext e ?_
      change w = db-X*(dX/Y)
      rw [← e,hw]
      change w = X*v+w-X*v
      ring

/-- The Jacobian of the horizontal vector field applied to an invariant
increment equals its derivative along the short connection. -/
theorem transport_tangent_variation (A B X Y b α β v w : K)
    (curve : Y^2 = 4*X^3-A*X-B) :
    let H := 6*X^2-A/2
    let dX := Y*v
    let dY := H*v
    let db := X*v+w
    let X' := β*Y*b-2*β*X^2-2*α*X+A*β/3
    let Y' := β*H*b-(3*α+3*β*X)*Y
    let A' := -4*α*A-6*β*B
    let v' := α*v+β*w
    let w' := -(A*β/12)*v-α*w
    β*(dY*b+Y*db)-4*β*X*dX-2*α*dX = Y'*v+Y*v' ∧
    β*(12*X*dX*b+H*db)-3*β*dX*Y-(3*α+3*β*X)*dY =
      (12*X*X'-A'/2)*v+H*v' ∧
    β*dX*b+(β*X-α)*db-β*dY/2 = X'*v+X*v'+w' := by
  dsimp only
  refine ⟨by ring,?_,by ring⟩
  linear_combination -3*β*v*curve

end Q484.Crystal

