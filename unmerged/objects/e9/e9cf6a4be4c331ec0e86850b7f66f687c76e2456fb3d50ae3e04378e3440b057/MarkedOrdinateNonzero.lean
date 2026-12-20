import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open WeierstrassCurve.Affine
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}

theorem markedOrdinateNonzero (A : (markedShort g₂ g₃).Point) :
    (2:ℕ) • A ≠ 0 ↔ markedY A ≠ 0 := by
  rw [two_nsmul, ne_eq, ne_eq]
  apply not_congr
  cases A with
  | zero => exact iff_of_true (zero_add _) rfl
  | some x y h =>
    change _ ↔ 2*y = 0
    constructor
    · intro ha
      have he := congrArg markedY (eq_neg_of_add_eq_zero_left ha)
      change 2*y = 2*((markedShort g₂ g₃).negY x y) at he
      simp only [negY,markedShort,zero_mul,add_zero,zero_add,sub_zero] at he
      linear_combination he / 2
    · intro hy
      apply Point.add_self_of_Y_eq
      rw [two_mul] at hy
      simpa [negY,markedShort] using eq_neg_of_add_eq_zero_left hy
#print axioms markedOrdinateNonzero
end Q484.HeightFull


