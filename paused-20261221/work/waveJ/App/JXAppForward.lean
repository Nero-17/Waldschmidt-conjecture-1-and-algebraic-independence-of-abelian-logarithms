import JVAppMatrix
import JWAppNorm

namespace Q484.JVAppMatrix

variable {n : ℕ} {z : Fin n → ℂ} {B : ℝ}

theorem forward_entry_bound (hz : ∀ i, ‖z i‖ ≤ B) (r i : Fin n) :
    ‖V z r i‖ ≤ max 1 B ^ (n - 1) := by
  change ‖z i ^ r.val / (r.val.factorial : ℂ)‖ ≤ _
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hf : (1 : ℝ) ≤ (r.val.factorial : ℝ) := by
    exact_mod_cast (show 1 ≤ r.val.factorial from Nat.factorial_pos r.val)
  calc
    _ ≤ ‖z i‖ ^ r.val := div_le_self (by positivity) hf
    _ ≤ max 1 B ^ r.val :=
      pow_le_pow_left₀ (norm_nonneg _) ((hz i).trans (le_max_right _ _)) _
    _ ≤ max 1 B ^ (n - 1) :=
      pow_le_pow_right₀ (le_max_left _ _) (by have := r.isLt; omega)

theorem forward_euclidean_bound (hz : ∀ i, ‖z i‖ ≤ B) :
    Real.sqrt (∑ r : Fin n, ∑ i : Fin n, ‖V z r i‖ ^ 2) ≤
      (n : ℝ) * max 1 B ^ (n - 1) := by
  have hm : 0 ≤ max (1 : ℝ) B := le_trans zero_le_one (le_max_left _ _)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _r : Fin n, ∑ _i : Fin n, (max 1 B ^ (n - 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (forward_entry_bound hz r i) 2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

theorem forward_mulVec_euclidean (hz : ∀ i, ‖z i‖ ≤ B) (x : Fin n → ℂ) :
    ∑ r, ‖((V z).mulVec x) r‖ ^ 2 ≤
      ((n : ℝ) * max 1 B ^ (n - 1)) ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
  jwMatrixEuclidean (V z) x (forward_entry_bound hz)

end Q484.JVAppMatrix
