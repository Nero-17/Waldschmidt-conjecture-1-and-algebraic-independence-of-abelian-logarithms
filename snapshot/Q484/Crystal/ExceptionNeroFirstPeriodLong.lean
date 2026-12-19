import Q484.Crystal.ExceptionNeroFirstGeometricThree

namespace Q484.Crystal.NeroFirstCopy
open Matrix
variable {F : Type} [Field F] [NumberField F] [Algebra F ℂ]

/-- Row convention. The second row integrates η_X = η_x - (a₂/3) λ. -/
def longPeriodShift (a : F) : Matrix (Fin 2) (Fin 2) F :=
  !![1,0;-(a/3),1]

set_option maxHeartbeats 1200000 in
theorem firstPeriodLong (a b : F) (A : Matrix (Fin 2) (Fin 2) F)
    (Ω Ω' : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (period : A.map (algebraMap F ℂ) * Ω = Ω' * B.map (Rat.castHom ℂ)) :
    ((longPeriodShift b * A * longPeriodShift (-a)).map (algebraMap F ℂ) *
      ((longPeriodShift a).map (algebraMap F ℂ) * Ω) =
      ((longPeriodShift b).map (algebraMap F ℂ) * Ω') * B.map (Rat.castHom ℂ)) ∧
    ((longPeriodShift a).map (algebraMap F ℂ) * Ω).det = Ω.det ∧
    ((longPeriodShift b).map (algebraMap F ℂ) * Ω').det = Ω'.det ∧
    (longPeriodShift b * A * longPeriodShift (-a)).det = A.det := by
  have det (c : F) : (longPeriodShift c).det = 1 := by
    simp [longPeriodShift, Matrix.det_fin_two]
  have detC (c : F) : ((longPeriodShift c).map (algebraMap F ℂ)).det = 1 := by
    simp [longPeriodShift, Matrix.det_fin_two]
  have prod (U V : Matrix (Fin 2) (Fin 2) F) :
      (U * V).map (algebraMap F ℂ) =
      U.map (algebraMap F ℂ) * V.map (algebraMap F ℂ) := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have inv : longPeriodShift (-a) * longPeriodShift a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [longPeriodShift, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, neg_div] <;> ring
  refine ⟨?_, by rw [Matrix.det_mul, detC, one_mul],
    by rw [Matrix.det_mul, detC, one_mul], by simp [Matrix.det_mul, det]⟩
  rw [← Matrix.mul_assoc, ← prod, Matrix.mul_assoc (longPeriodShift b * A),
    inv, mul_one, prod, Matrix.mul_assoc, period, Matrix.mul_assoc]

#print axioms firstPeriodLong
end Q484.Crystal.NeroFirstCopy
