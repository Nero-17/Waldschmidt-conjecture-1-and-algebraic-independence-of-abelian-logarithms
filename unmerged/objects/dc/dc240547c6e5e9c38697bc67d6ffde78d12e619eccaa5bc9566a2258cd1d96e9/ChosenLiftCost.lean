import Q484.SignedFull.DirectChosenBudget
namespace Q484.HeightGrid
theorem chosen_lift_cost (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : 0 ≤ M) :
    Real.logb 2 ((p^(2*⌈M / (Real.log p / Real.log 2)⌉₊) : ℕ) : ℝ) ≤
      2*M+2*Real.logb 2 p := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : 0 < Real.log p / Real.log 2 := div_pos (Real.log_pos hp) (Real.log_pos (by norm_num))
  have hs := (Nat.ceil_lt_add_one (div_nonneg hM hl.le)).le
  have he := mul_le_mul_of_nonneg_right hs hl.le
  rw [add_mul, div_mul_cancel₀ M hl.ne', one_mul] at he
  rw [Nat.cast_pow, Real.logb, Real.log_pow, Real.logb]
  push_cast
  rw [mul_div_assoc]
  linarith
#print axioms chosen_lift_cost
end Q484.HeightGrid
