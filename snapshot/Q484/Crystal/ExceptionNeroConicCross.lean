import Mathlib

namespace Q484.Crystal

theorem exceptionNeroConicCross {E : Type*} [Field E]
    (u r : Fin 3 → E) (hr : r ≠ 0)
    (h₀ : u 1 * r 2 = u 2 * r 1)
    (h₁ : u 2 * r 0 = u 0 * r 2)
    (h₂ : u 0 * r 1 = u 1 * r 0) :
    ∃ l : E, u = l • r := by
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  have minors (a b : Fin 3) : u a * r b = u b * r a := by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₀.symm | exact h₁.symm | exact h₂.symm
  refine ⟨u j / r j, ?_⟩
  funext i
  change u i = u j / r j * r i
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  exact minors i j

#print axioms exceptionNeroConicCross
end Q484.Crystal
