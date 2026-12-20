import Q484.Unnumbered.OrdinaryRealN6

namespace Q484.Unnumbered
open Matrix

theorem ordinarySlopes23 {K : Type*} [Field K]
    (R₀ C : Matrix (Fin 2) (Fin 2) K) (a : Fin 2 → K)
    (slope : K → ℝ) (one : slope (a 0) = 1) (zero : slope (a 1) = 0)
    (first : R₀ 0 ᵥ* C = a 0 • R₀ 0)
    (second : R₀ 1 ᵥ* C = a 1 • R₀ 1) :
    Function.Injective a ∧ R₀ * C = diagonal a * R₀ := by
  have h : a 0 ≠ a 1 := by
    intro eq
    exact one_ne_zero (one.symm.trans ((congrArg slope eq).trans zero))
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  · ext i j
    rw [diagonal_mul]
    change (R₀ i ᵥ* C) j = (a i • R₀ i) j
    fin_cases i
    · exact congrFun first j
    · exact congrFun second j

#print axioms ordinarySlopes23
end Q484.Unnumbered
