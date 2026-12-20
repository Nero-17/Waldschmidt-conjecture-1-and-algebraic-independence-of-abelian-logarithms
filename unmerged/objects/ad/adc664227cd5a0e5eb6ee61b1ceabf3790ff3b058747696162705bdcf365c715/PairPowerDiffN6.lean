import Mathlib
namespace Q484.MovingCompare
theorem pairPowerDiffN6 {x y : ℂ} {M δ : ℝ} (n : ℕ) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hd : ‖x-y‖ ≤ δ) :
    ‖x^n / (n.factorial : ℂ) - y^n / (n.factorial : ℂ)‖ ≤ (n : ℝ) * M^n * δ := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  have hd0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have hp : ‖x^n-y^n‖ ≤ (n : ℝ) * M^n * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      have hle : ‖y‖^n ≤ M^(n+1) := (pow_le_pow_left₀ (norm_nonneg y) hy n).trans
        (pow_le_pow_right₀ hM (Nat.le_succ n))
      refine (add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
        (mul_le_mul hle hd (norm_nonneg _) (by positivity))).trans ?_
      rw [Nat.cast_succ, pow_succ]
      exact le_of_eq (by ring)
  rw [← sub_div, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos n : (1:ℝ) ≤ n.factorial)).trans hp
#print axioms pairPowerDiffN6
end Q484.MovingCompare
