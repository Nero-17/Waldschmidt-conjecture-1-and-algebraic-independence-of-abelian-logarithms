import Mathlib

namespace Q484.CrystalFull

def descend72NormCurveN7 {R : Type*} [CommRing R] (a : Fin 6 → R) :
    WeierstrassCurve R where
  a₁ := -a 4
  a₂ := a 3
  a₃ := -(a 5 * a 2)
  a₄ := a 5 * a 1
  a₆ := a 5 ^ 2 * a 0

theorem descend72NormScaleN7 {R : Type*} [CommRing R] (a : Fin 6 → R) (X Y : R)
    (h : Y ^ 2 = ∑ j : Fin 6, a j * ![1, X, Y, X ^ 2, X * Y, X ^ 3] j) :
    (descend72NormCurveN7 a).toAffine.Equation (a 5 * X) (a 5 * Y) := by
  have emptySum (f : Fin 0 → R) : ∑ i, f i = 0 := by simp
  simp only [Fin.sum_univ_succ, emptySum, add_zero] at h
  change Y ^ 2 = a 0 * 1 + (a 1 * X + (a 2 * Y + (a 3 * X ^ 2 +
    (a 4 * (X * Y) + a 5 * X ^ 3)))) at h
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [descend72NormCurveN7, WeierstrassCurve.toAffine]
  linear_combination (a 5) ^ 2 * h

#print axioms descend72NormScaleN7
end Q484.CrystalFull
