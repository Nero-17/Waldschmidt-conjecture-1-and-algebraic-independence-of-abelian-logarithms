import Mathlib

namespace Q484.JointCrystal
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] (E : WeierstrassCurve.Affine K)

theorem entry75ShortEquation (x y : K) (h : E.Equation x y) :
    (y + (E.a₁*x + E.a₃)/2)^2 =
      (x + E.b₂/12)^3 + (-E.c₄/48)*(x + E.b₂/12) + (-E.c₆/864) := by
  rw [equation_iff] at h
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination h

theorem entry75ShortChord (x y u v w z : K) (hx : x ≠ u)
    (hw : w = E.addX x u ((y-v)/(x-u))) (hz : z = E.addY x u y ((y-v)/(x-u))) :
    let X := x + E.b₂/12
    let Y := y + (E.a₁*x + E.a₃)/2
    let U := u + E.b₂/12
    let V := v + (E.a₁*u + E.a₃)/2
    let W := w + E.b₂/12
    let Z := z + (E.a₁*w + E.a₃)/2
    let l := (V-Y)/(U-X)
    W = l^2-X-U ∧ Z = -Y-l*(W-X) := by
  have hs : ((v + (E.a₁*u + E.a₃)/2) - (y + (E.a₁*x + E.a₃)/2)) /
      ((u + E.b₂/12) - (x + E.b₂/12)) = (y-v)/(x-u) + E.a₁/2 := by
    rw [add_sub_add_right_eq_sub]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]
    <;> ring
  dsimp only
  rw [hs,hw,hz]
  constructor
  · rw [addX, WeierstrassCurve.b₂]
    ring
  · rw [addY, negAddY, negY]
    ring

#print axioms entry75ShortEquation
#print axioms entry75ShortChord
end Q484.JointCrystal

