import Mathlib

namespace Q484.Crystal

theorem exceptionNeroSquareDual {d : ℕ}
    (E : Fin 3 → Matrix (Fin d) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d) ℚ)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0) :
    (∀ i, (∑ a, P a).map (Rat.castHom ℂ) * ((E i).map (Rat.castHom ℂ) * U) = U) ∧
    (∀ i, (U⁻¹ * (P 0).map (Rat.castHom ℂ)) * ((E i).map (Rat.castHom ℂ) * U) =
      if i = 0 then 1 else 0) := by
  have one : (1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℂ) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have zero : (0 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℂ) = 0 := by
    ext i j
    simp
  constructor
  · intro i
    have he : (∑ a, P a) * E i = 1 := by
      rw [Matrix.sum_mul]
      simp [hp]
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, he, one, Matrix.one_mul]
  · intro i
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((P 0).map (Rat.castHom ℂ)),
      ← Matrix.map_mul, hp]
    by_cases hi : i = 0
    · subst i
      rw [if_pos rfl, if_pos rfl, one, Matrix.one_mul,
        Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu)]
    · rw [if_neg (Ne.symm hi), if_neg hi, zero, Matrix.zero_mul, Matrix.mul_zero]

#print axioms exceptionNeroSquareDual
end Q484.Crystal
