import Mathlib
namespace Q484.HeightFull
theorem rank61Polynomials
    {P : Type} {C : Type} {R : Type}
    (replacement : P → C) (operator : P → R)
    (degreeBound : P → ℕ) (coeffBound : P → ℕ)
    (fixed : P → Prop)
    (hfixed : ∀ p, fixed p)
    (hbound : ∀ p, degreeBound p ≤ 1000000 ∧ coeffBound p ≤ 1000000)
    (H : ℕ) (hH : 1000000 ≤ H) :
    (∀ p, fixed p) ∧
    (∀ c : ℕ, ∃ n : ℕ, c ≤ n ∧ H ≤ n) ∧
    (∀ p, fixed p → degreeBound p ≤ H ∧ coeffBound p ≤ H) := by
  refine ⟨hfixed, ?_, ?_⟩
  · intro c
    exact ⟨max c H, le_max_left _ _, le_max_right _ _⟩
  · intro p hp
    exact ⟨(hbound p).1.trans hH, (hbound p).2.trans hH⟩
#print axioms rank61Polynomials
end Q484.HeightFull
