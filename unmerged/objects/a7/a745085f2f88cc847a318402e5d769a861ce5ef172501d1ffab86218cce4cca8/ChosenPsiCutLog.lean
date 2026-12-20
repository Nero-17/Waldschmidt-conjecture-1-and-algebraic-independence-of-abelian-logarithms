import Mathlib
namespace Q484.Signed.Direct

theorem psi_cut_log_bound {cut : ℕ} {X : ℝ} (hX : 1 ≤ X) (hc : (cut:ℝ) ≤ X) :
    (cut:ℝ) * Real.log 24 + 3 * Real.log ((2*cut).factorial:ℝ) ≤
      X * (Real.log 24 + 6 * Real.log (2*X)) := by
  have h₂ : 1 ≤ 2*X := by linarith
  have hcast : ((2*cut:ℕ):ℝ) ≤ 2*X := by push_cast; linarith
  have hf : ((2*cut).factorial:ℝ) ≤ (2*X)^(2*cut) := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast (2*cut))
    exact_mod_cast Nat.factorial_le_pow (2*cut)
  have hl := Real.log_le_log (by positivity) hf
  rw [Real.log_pow] at hl
  have hx := hl.trans (mul_le_mul_of_nonneg_right hcast (Real.log_nonneg h₂))
  calc
    _ ≤ X * Real.log 24 + 3 * (2*X * Real.log (2*X)) :=
      add_le_add (mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num)))
        (mul_le_mul_of_nonneg_left hx (by norm_num))
    _ = _ := by ring

theorem psi_cut_log {C₁ P : ℝ} (hC : 1 ≤ C₁) (hP : 1 ≤ P) :
    let cut := ⌈C₁*P⌉₊
    (cut:ℝ) * Real.log 24 + 3 * Real.log ((2*cut).factorial:ℝ) ≤
      (C₁+1)*P * (Real.log 24 + 6 * Real.log (2*(C₁+1)*P)) := by
  intro cut
  rw [mul_assoc 2 (C₁+1) P]
  apply psi_cut_log_bound (one_le_mul_of_one_le_of_one_le (by linarith) hP)
  exact (Nat.ceil_lt_add_one (show 0 ≤ C₁*P by positivity)).le.trans (by linarith)

#print axioms psi_cut_log
end Q484.Signed.Direct
