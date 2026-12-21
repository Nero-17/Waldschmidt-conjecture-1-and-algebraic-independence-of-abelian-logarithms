import Mathlib

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L : Type} [Field L] [DecidableEq L] [CharP L 3]

theorem exceptionNeroSpecialN7Tangent (W : WeierstrassCurve L) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : L}
    (hP : W.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (ht : W.a₂ * y ^ 2 = (W.a₂ * x - W.a₄) ^ 2) :
    (3 : ℕ) • Point.some x y hP = 0 := by
  have hc : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  have hd : (2 : L) = -1 := by linear_combination hc
  change W.toAffine.a₁ = 0 at h₁
  change W.toAffine.a₃ = 0 at h₃
  have den : y - W.toAffine.negY x y = -y := by
    rw [negY, h₁, h₃, zero_mul, sub_zero, sub_zero, sub_neg_eq_add, ← two_mul, hd]
    ring
  have hn : y ≠ W.toAffine.negY x y :=
    sub_ne_zero.mp (den.symm ▸ neg_ne_zero.mpr hy)
  have hs : W.toAffine.slope x x y y ^ 2 = W.toAffine.a₂ := by
    rw [slope_of_Y_ne rfl hn, den, hc, hd, h₁, div_pow, neg_sq]
    apply (div_eq_iff (pow_ne_zero 2 hy)).mpr
    change W.toAffine.a₂ * y ^ 2 = (W.toAffine.a₂ * x - W.toAffine.a₄) ^ 2 at ht
    rw [ht]
    ring
  have hx : W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    rw [addX, hs, h₁]
    linear_combination -x * hc
  rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, two_nsmul,
    add_eq_zero_iff_eq_neg, Point.add_self_of_Y_ne hn, Point.neg_some, Point.some.injEq]
  refine ⟨hx, ?_⟩
  rw [addY, negAddY, hx]
  simp

theorem exceptionNeroSpecialN7TangentExists (W : WeierstrassCurve L) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : L}
    (hP : W.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (ht : W.a₂ * y ^ 2 = (W.a₂ * x - W.a₄) ^ 2) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 :=
  ⟨_, Point.some_ne_zero hP, exceptionNeroSpecialN7Tangent W h₁ h₃ hP hy ht⟩

#print axioms exceptionNeroSpecialN7TangentExists
end Q484.Crystal
