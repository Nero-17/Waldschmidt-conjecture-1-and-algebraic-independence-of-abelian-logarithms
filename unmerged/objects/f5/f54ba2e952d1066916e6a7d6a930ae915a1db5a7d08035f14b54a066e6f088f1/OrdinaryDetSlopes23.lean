import Q484.Unnumbered.OrdinarySlopes23

namespace Q484.Unnumbered
open Matrix

theorem ordinaryDetSlopes23 {K : Type*} [Field K]
    (R₀ C : Matrix (Fin 2) (Fin 2) K) (a : Fin 2 → K)
    (slope : K → ℝ) (basis : IsUnit R₀) (p : K) (f : ℕ)
    (det : C.det = p ^ f) (normalized : slope (p ^ f) = 1)
    (add : slope (a 0 * a 1) = slope (a 0) + slope (a 1))
    (zero : slope (a 1) = 0)
    (first : R₀ 0 ᵥ* C = a 0 • R₀ 0)
    (second : R₀ 1 ᵥ* C = a 1 • R₀ 1) :
    slope (a 0) = 1 ∧ Function.Injective a ∧ R₀ * C = diagonal a * R₀ := by
  have cm : R₀ * C = diagonal a * R₀ := by
    ext i j
    rw [diagonal_mul]
    change (R₀ i ᵥ* C) j = (a i • R₀ i) j
    fin_cases i
    · exact congrFun first j
    · exact congrFun second j
  have hdet := congrArg Matrix.det cm
  rw [Matrix.det_mul, Matrix.det_mul, det, Matrix.det_diagonal, Fin.prod_univ_two,
    mul_comm R₀.det] at hdet
  have nz := ((Matrix.isUnit_iff_isUnit_det R₀).mp basis).ne_zero
  have prod : p ^ f = a 0 * a 1 := mul_right_cancel₀ nz hdet
  rw [prod, add, zero, add_zero] at normalized
  exact ⟨normalized, ordinarySlopes23 R₀ C a slope normalized zero first second⟩

#print axioms ordinaryDetSlopes23
end Q484.Unnumbered
