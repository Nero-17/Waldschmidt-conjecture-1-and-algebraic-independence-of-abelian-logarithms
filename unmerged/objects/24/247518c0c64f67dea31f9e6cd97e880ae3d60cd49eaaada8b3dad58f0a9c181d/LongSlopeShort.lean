import Q484.HeightFull.LongDiskSlope
import Q484.Crystal.TraceSlopeCoordinate
namespace Q484.Height
open WeierstrassCurve.Affine Q484.HeightDisk Q484.Crystal
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] (E : WeierstrassCurve K)
theorem longSlopeShort (x y u v : K) (h : x ≠ u) :
    E.toAffine.slope x u y v + E.a₁/2 =
      ((2*y+E.a₁*x+E.a₃)-(2*v+E.a₁*u+E.a₃))/(2*((x+E.b₂/12)-(u+E.b₂/12))) := by
  rw [slope_of_X_ne h,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

variable [E.IsElliptic]
theorem longDiskSlopeShort (P Q : E.toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ Q) (ho : P ≠ -Q) :
    let x := fun R => affineCoords E.toAffine R false
    let y := fun R => affineCoords E.toAffine R true
    let X := fun R => x R + E.b₂/12
    let Y := fun R => 2*y R+E.a₁*x R+E.a₃
    longDiskSlope E P Q = (Y P - Y Q)/(2*(X P - X Q)) := by
  have sep := (trace_slope_coordinate E.toAffine Q P hq hp hne ho).symm
  have nz : P + Q ≠ 0 := fun he => ho (eq_neg_of_add_eq_zero_left he)
  rw [longDiskSlope, if_neg (by simp [hp,hq,nz])]
  cases P with
  | zero => exact (hp rfl).elim
  | some x y _ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v _ => exact longSlopeShort E x y u v sep
#print axioms longSlopeShort
#print axioms longDiskSlopeShort
end Q484.Height
