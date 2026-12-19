import Mathlib

namespace Q484.CrystalFull

set_option maxHeartbeats 1500000 in
theorem jet_slope_diff {F K : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]
    (D : Derivation F K K) (A B α β xP yP xQ yQ bP bQ rP rQ m xR yR : K)
    (hp : yP^2 = 4*xP^3 - A*xP - B) (hq : yQ^2 = 4*xQ^3 - A*xQ - B)
    (hne : xP ≠ xQ) (hm : m = (yP-yQ)/(2*(xP-xQ)))
    (hx : xR = m^2-xP-xQ) (hy : yR = 2*m*(xP-xR)-yP)
    (dxp : D xP = β*yP*bP - 2*β*xP^2 - 2*α*xP + A*β/3 + yP*rP)
    (dyp : D yP = β*(6*xP^2-A/2)*bP - (3*α+3*β*xP)*yP + (6*xP^2-A/2)*rP)
    (dxq : D xQ = β*yQ*bQ - 2*β*xQ^2 - 2*α*xQ + A*β/3 + yQ*rQ)
    (dyq : D yQ = β*(6*xQ^2-A/2)*bQ - (3*α+3*β*xQ)*yQ + (6*xQ^2-A/2)*rQ) :
    D m = (xP-xR)*(β*bP+rP) + (xQ-xR)*(β*bQ+rQ) +
      (β*xR-α)*m - β*(yP+yQ-yR)/2 := by
  have hn := sub_ne_zero.mpr hne
  have h2 : 2*(xP-xQ) ≠ 0 := mul_ne_zero (by norm_num) hn
  have slope := (eq_div_iff h2).mp hm
  have secant : 2*m*(yP+yQ) = 4*(xP^2+xP*xQ+xQ^2)-A := by
    apply mul_left_cancel₀ hn
    linear_combination (yP+yQ)*slope + hp - hq
  have left : 6*xP^2-A/2-2*m*yP = 2*(xP-xQ)*(xP-xR) := by
    rw [hx]
    linear_combination m*slope - secant/2
  have right : 6*xQ^2-A/2-2*m*yQ = 2*(xQ-xP)*(xQ-xR) := by
    rw [hx]
    linear_combination -m*slope - secant/2
  have hd := congrArg D slope
  have htwo : D 2 = 0 := by rw [one_add_one_eq_two.symm, map_add, Derivation.map_one_eq_zero, add_zero]
  rw [Derivation.leibniz, Derivation.leibniz, htwo, smul_zero, add_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, map_sub, map_sub, dxp, dxq, dyp, dyq] at hd
  apply mul_left_cancel₀ h2
  rw [hy]
  linear_combination hd + (β*bP+rP)*left - (β*bQ+rQ)*right + (3*α+β*(xP+2*xQ))*slope

end Q484.CrystalFull
