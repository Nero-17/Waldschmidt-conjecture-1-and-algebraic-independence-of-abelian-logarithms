import Q484.Crystal.Chord

namespace Q484.Crystal
open WeierstrassCurve.Affine

/-- The horizontal orbit sums to zero in characteristic three, including at y = 0. -/
theorem exceptionNeroSpecialN7Chord {L : Type*} [Field L] [DecidableEq L] [CharP L 3]
    (W : WeierstrassCurve L) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x y : L} (hP : W.toAffine.Nonsingular x y)
    (hQ : W.toAffine.Nonsingular (x + 1) y)
    (hR : W.toAffine.Nonsingular (x + 1 + 1) y) :
    Point.some (x + 1 + 1) y hR + Point.some (x + 1) y hQ + Point.some x y hP = 0 := by
  have hx : x + 1 + 1 ≠ x + 1 := by simp
  have ht : (3 : L) = 0 := by simpa using (CharP.cast_eq_zero L 3)
  have hs : x + 0 + (x + 1 + 1) + (x + 1) = 0 := by
    calc
      _ = 3 * (x + 1) := by ring
      _ = 0 := by rw [ht, zero_mul]
  change W.toAffine.a₁ = 0 at h₁
  change W.toAffine.a₂ = 0 at h₂
  change W.toAffine.a₃ = 0 at h₃
  rw [add_eq_zero_iff_eq_neg, Point.neg_some]
  apply (chord_add_iff hR hQ ((nonsingular_neg ..).mpr hP) hx).mpr
  unfold chordEquations
  rw [h₂, hs, negY, h₁, h₃]
  constructor <;> ring

#print axioms exceptionNeroSpecialN7Chord
end Q484.Crystal
