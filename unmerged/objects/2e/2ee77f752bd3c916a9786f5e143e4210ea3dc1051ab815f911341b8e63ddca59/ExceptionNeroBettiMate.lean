import Q484.Crystal.ExceptionFourDescent

namespace Q484.Crystal
open Matrix
variable {K ι D : Type} [Field K] [CharZero K] [Fintype D]

/-- The same quadratic generator works for a sum of ordered weight words.
The sign of the second dual row is absorbed by the Betti determinant. -/
theorem exceptionNeroBettiMate (bar : K ≃+* K) (hb : ∀ x, bar (bar x) = x)
    (w : K) (hw : bar w = -w)
    (basis : ∀ x : K, ∃ r s : ℚ, x = (r : K) + (s : K)*w)
    (a b : K) (s t : D → Finset ι) (c : D → K) :
    let P : Matrix (Fin 2) (Fin 2) K := !![a,bar a;b,bar b]
    ∃ A B : (ι → Fin 2) → ℚ, ∀ σ : K →+* ℂ, ∀ r : ι → Fin 2,
      σ (∑ d, P.det^(t d).card * c d * (∏ j ∈ s d, P⁻¹ 0 (r j)) *
        (∏ j ∈ t d, P⁻¹ 1 (r j))) = (A r : ℂ) + σ w * (B r : ℂ) ∧
      σ (∑ d, P.det^(t d).card * bar (c d) * (∏ j ∈ s d, P⁻¹ 1 (r j)) *
        (∏ j ∈ t d, -P⁻¹ 0 (r j))) = (A r : ℂ) - σ w * (B r : ℂ) := by
  intro P
  let f (r : ι → Fin 2) := ∑ d, P.det^(t d).card * c d *
    (∏ j ∈ s d, P⁻¹ 0 (r j)) * (∏ j ∈ t d, P⁻¹ 1 (r j))
  choose A B h using fun r => basis (f r)
  have rows : bar P.det = -P.det ∧ (∀ i, bar (P⁻¹ 0 i) = P⁻¹ 1 i) ∧
      (∀ i, bar (P⁻¹ 1 i) = P⁻¹ 0 i) := exceptionFourBettiRows bar hb a b
  refine ⟨A,B,?_⟩
  intro σ r
  constructor
  · change σ (f r) = _
    rw [h, map_add, map_mul, map_ratCast, map_ratCast, mul_comm]
  · have mate : bar (f r) = ∑ d, P.det^(t d).card * bar (c d) *
        (∏ j ∈ s d, P⁻¹ 1 (r j)) * (∏ j ∈ t d, -P⁻¹ 0 (r j)) := by
      unfold f
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact exceptionFourBettiConj bar P.det (c d) rows.1 (s d) (t d) rfl
        (fun j => P⁻¹ 0 (r j)) (fun j => P⁻¹ 1 (r j))
        (fun j => rows.2.1 (r j)) (fun j => rows.2.2 (r j))
    rw [← mate, h]
    simp only [map_add, map_mul, map_ratCast, hw, map_neg]
    ring

#print axioms exceptionNeroBettiMate
end Q484.Crystal
