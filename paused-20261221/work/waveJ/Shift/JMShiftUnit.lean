import Mathlib
namespace Q484.Main
theorem shift_normalize_coordinate {K I : Type*} [NormedField K]
    (terms : Finset I) (a b : I → K) (X : K) (d : ℕ) (hx : ‖X‖ = 1)
    (heq : ∑ i ∈ terms, a i * b i = X ^ d) :
    ∃ a' : I → K, (∑ i ∈ terms, a' i * b i) = 1 ∧ ∀ i, ‖a' i‖ = ‖a i‖ := by
  have hn : X ^ d ≠ 0 := pow_ne_zero _ (fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx)
  refine ⟨fun i => (X ^ d)⁻¹ * a i, ?_, ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, heq, inv_mul_cancel₀ hn]
  · intro i
    rw [norm_mul, norm_inv, norm_pow, hx, one_pow, inv_one, one_mul]
end Q484.Main
#print axioms Q484.Main.shift_normalize_coordinate
