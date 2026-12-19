import Mathlib

namespace Q484.JointCrystal

/-- Fix the common precision before choosing individual Fourier witnesses. -/
theorem pairRealDyadicN7 {n : ℕ} {uMax P P' Rs T : ℝ}
    (budget : (n:ℝ) * uMax ≤ P' * Real.log 2) :
    0 ≤ (2:ℝ)^P' ∧ Real.exp uMax ^ n ≤ (2:ℝ)^P' ∧
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ (2:ℝ)^(-(P * Rs ^ T)) ∧
      ∀ b : ℕ, ⌈P * Rs ^ T⌉₊ ≤ b → (1 / 2 : ℝ)^b ≤ ε := by
  refine ⟨by positivity, ?_, (2:ℝ)^(-(P * Rs ^ T)), by positivity, le_rfl, ?_⟩
  · rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.exp_le_exp, mul_comm (Real.log 2)]
    exact budget
  · intro b hb
    have h : P * Rs ^ T ≤ (b:ℝ) := (Nat.ceil_le).mp hb
    calc
      (1 / 2 : ℝ)^b = (2:ℝ)^(-(b:ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
          one_div, inv_pow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

#print axioms pairRealDyadicN7
end Q484.JointCrystal
