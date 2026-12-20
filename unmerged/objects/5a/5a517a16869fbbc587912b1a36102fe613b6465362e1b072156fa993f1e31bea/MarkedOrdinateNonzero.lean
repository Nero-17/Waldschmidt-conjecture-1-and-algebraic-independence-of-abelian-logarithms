import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open WeierstrassCurve.Affine
variable {F : Type} [Field F] {g₂ g₃ : F}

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
      have e : y = (markedShort g₂ g₃).negY x y := by
        have e' := eq_neg_of_add_eq_zero_left ha
        change Point.some x y h = Point.some _ _ _ at e'
        exact (Point.some.inj e').2
      simp [negY,markedShort] at e
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp e
    · intro hy
      apply Point.add_self_of_Y_eq
      rw [two_mul] at hy
      simpa [negY,markedShort] using eq_neg_of_add_eq_zero_left hy
#print axioms markedOrdinateNonzero
end Q484.HeightFull
