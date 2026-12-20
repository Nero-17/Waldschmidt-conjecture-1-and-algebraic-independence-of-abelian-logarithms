import Mathlib

namespace Q484.Crystal

/-- The two off-diagonal entries of a real complex structure have
opposite signs, and their difference has absolute value at least two. -/
theorem exceptionRealAxis (J : Matrix (Fin 2) (Fin 2) ℝ)
    (sq : J * J = -1) :
    1 ≤ |-(!![0,-1;1,0] * J).trace / 2| := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) sq
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  rw [le_abs]
  by_contra! h'
  nlinarith [sq_nonneg (J 0 0), sq_nonneg (J 0 1 + J 1 0),
    mul_pos (sub_pos.mpr h'.1) (sub_pos.mpr h'.2)]

/-- A normalized pair of distinct Hamilton axes has strictly smaller
absolute scalar product than a pair of real complex structures. -/
theorem exceptionAxisObstruction (J : Matrix (Fin 2) (Fin 2) ℝ)
    (sq : J * J = -1) (a b c : ℝ) (norm : a^2 + b^2 + c^2 = 1)
    (distinct : b ≠ 0 ∨ c ≠ 0) :
    -(!![0,-1;1,0] * J).trace / 2 ≠ a := by
  intro h
  have ht := exceptionRealAxis J sq
  rw [h] at ht
  have ha : 1 ≤ a^2 := by nlinarith [sq_abs a]
  rcases distinct with hb|hc
  · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg c]
  · nlinarith [sq_pos_of_ne_zero hc, sq_nonneg b]

#print axioms exceptionRealAxis
#print axioms exceptionAxisObstruction
end Q484.Crystal
