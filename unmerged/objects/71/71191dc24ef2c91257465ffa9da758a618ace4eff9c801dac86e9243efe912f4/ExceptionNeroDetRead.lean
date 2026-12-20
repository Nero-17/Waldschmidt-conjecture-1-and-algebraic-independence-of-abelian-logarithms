import Q484.Crystal.ExceptionNeroStep

namespace Q484.Crystal
variable {K : Type} [Field K]

/-- Split the prescribed determinant pairs first. The physical balanced
readout is the alternating coordinate, including its exact normalization. -/
theorem exceptionNeroDetRead (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 1)
    (x y : Fin 2 → K) :
    (M 0 0 * M 1 0 - M 1 0 * M 0 0) * x 0 +
    (M 0 1 * M 1 0 - M 1 1 * M 0 0) * x 1 +
    (M 0 0 * M 1 1 - M 1 0 * M 0 1) * y 0 +
    (M 0 1 * M 1 1 - M 1 1 * M 0 1) * y 1 =
    (exceptionNeroStepMap 1 K (x,y)).2.2.2 0 := by
  rw [Matrix.det_fin_two] at hM
  have he : (exceptionNeroStepMap 1 K (x,y)).2.2.2 0 = y 0 - x 1 := by
    change (((1:ℕ):K) - ((0:ℕ):K)) * y 0 - (((0:ℕ):K)+1) * x 1 = _
    simp
  rw [he]
  linear_combination (y 0 - x 1) * hM
end Q484.Crystal
