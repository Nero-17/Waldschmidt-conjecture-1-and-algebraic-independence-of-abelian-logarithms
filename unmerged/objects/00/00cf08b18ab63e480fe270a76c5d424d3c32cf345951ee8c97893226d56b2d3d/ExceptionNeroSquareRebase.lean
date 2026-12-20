import Mathlib

namespace Q484.Crystal

variable {d₀ : ℕ} (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)

theorem exceptionNeroSquareRebase (hr : ∀ i, (R i).det ≠ 0)
    (i : Fin 3) (x : Fin d₀ → ℂ)
    (hx : ∃ v : Fin 2 → ℂ, x = ((E i).map (Rat.castHom ℂ)).mulVec v) :
    ∃ u : Fin 2 → ℂ, x = ((E i * R i).map (Rat.castHom ℂ)).mulVec u := by
  obtain ⟨v,rfl⟩ := hx
  refine ⟨(((R i)⁻¹).map (Rat.castHom ℂ)).mulVec v,?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hr i)), Matrix.mul_one]

theorem exceptionNeroSquareRebaseProj (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)
    (hr : ∀ i, (R i).det ≠ 0)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0) :
    ∀ i j, ((R i)⁻¹ * P i) * (E j * R j) = if i = j then 1 else 0 := by
  intro i j
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P i), hp]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hr i))]
  · rw [if_neg h, Matrix.zero_mul, Matrix.mul_zero]

#print axioms exceptionNeroSquareRebase
#print axioms exceptionNeroSquareRebaseProj
end Q484.Crystal
