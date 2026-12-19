import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstIndex (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (m : ℕ) (hm : 0 < m)
    (scale : A.map (Int.castRingHom ℚ) = (m : ℚ) • B)
    (index : A.det = (m : ℤ)^2) : B.det = 1 := by
  have h : (A.map (Int.castRingHom ℚ)).det = (m : ℚ)^2 := by
    rw [Matrix.det_fin_two] at index ⊢
    change (A 0 0 : ℚ) * (A 1 1 : ℚ) - (A 0 1 : ℚ) * (A 1 0 : ℚ) = (m : ℚ)^2
    exact_mod_cast index
  rw [scale, Matrix.det_smul, Fintype.card_fin] at h
  apply mul_left_cancel₀ (show (m : ℚ)^2 ≠ 0 by positivity)
  rw [mul_one]
  exact h

end Q484.Crystal.NeroFirstCopy
