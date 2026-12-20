import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMSquare (Ω : Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℚ)
    (z : ℂ) (hz : z^2 = -3) (hΩ : Ω.det ≠ 0)
    (cm : !![z,0;0,-z] * Ω = Ω * C.map (Rat.castHom ℂ)) :
    C*C = (-3:ℚ) • 1 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![z,0;0,-z]
  have sq : D * D = (-3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ← pow_two, hz]
  let A := C.map (Rat.castHom ℂ)
  have eq : D * Ω = Ω * A := cm
  have h : Ω * (A * A) = Ω * ((-3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← Matrix.mul_assoc, ← eq, Matrix.mul_assoc, ← eq, ← Matrix.mul_assoc, sq,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have e := congrArg (fun X => Ω⁻¹ * X) h
  change Ω⁻¹ * (Ω * (A * A)) = Ω⁻¹ * (Ω * ((-3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) at e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Ω⁻¹ Ω,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΩ), one_mul, one_mul] at e
  ext i j
  apply (Rat.castHom ℂ).injective
  simpa [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) e

#print axioms firstCMSquare
end Q484.Crystal.NeroFirstCopy
