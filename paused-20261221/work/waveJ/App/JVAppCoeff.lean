import Mathlib
namespace Q484
open Polynomial
theorem jvAppCoeffLinear (p : Polynomial ℂ) (a : ℂ) {M B : ℝ}
    (hp : ∀ n, ‖p.coeff n‖ ≤ M) (ha : ‖a‖ ≤ B) (n : ℕ) :
    ‖(p * (X - C a)).coeff n‖ ≤ M * (1 + B) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hp 0)
  have hX : ‖(p * X).coeff n‖ ≤ M := by
    cases n with
    | zero => simpa using hM
    | succ k => simpa only [coeff_mul_X] using hp k
  rw [mul_sub, coeff_sub, coeff_mul_C, mul_add, mul_one]
  refine (norm_sub_le _ _).trans (add_le_add hX ?_)
  rw [norm_mul]
  exact mul_le_mul (hp n) ha (norm_nonneg _) hM

theorem jvAppCoeffProd {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    {B : ℝ} (hz : ∀ i ∈ s, ‖z i‖ ≤ B) (n : ℕ) :
    ‖(∏ i ∈ s, (X - C (z i))).coeff n‖ ≤ (1 + B) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_comm (X - C (z i))]
    exact jvAppCoeffLinear _ _ (ih (fun j hj => hz j (Finset.mem_insert_of_mem hj)))
      (hz i (Finset.mem_insert_self i s)) n
end Q484


