import JACMIntegral

namespace Q484.JointCrystal

variable {K : Type*} [NormedField K] [CharZero K]

theorem cmFormalPrimitive_twice_bound
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (a : ℕ → K) (C M P : ℝ) (hC : 0 ≤ C) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (ha : ∀ n, ‖a n‖ ≤ C * M ^ n)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n) (n : ℕ) :
    ‖cmFormalPrimitive (cmFormalPrimitive a) n‖ ≤ C * (M * P) ^ n := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hnat (j : ℕ) : ‖(j : K)‖ ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      exact (hu _ _).trans (max_le ih (le_of_eq norm_one))
  match n with
  | 0 =>
    rw [(cmFormalPrimitive_twice_spec a).1, norm_zero]
    positivity
  | 1 =>
    rw [(cmFormalPrimitive_twice_spec a).2.1, norm_zero]
    positivity
  | j + 2 =>
    have he : cmFormalPrimitive (cmFormalPrimitive a) (j + 2) =
        a j * (j.factorial : K) * (((j + 2).factorial : K)⁻¹) := by
      rw [cmFormalPrimitive_twice_coeff, ← div_eq_mul_inv]
      apply (div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : j + 1 ≠ 0)) (Nat.cast_ne_zero.mpr (by omega : j + 2 ≠ 0))) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 2)))).2
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    rw [he, norm_mul, norm_mul, mul_pow, ← mul_assoc]
    refine mul_le_mul ?_ (hf (j + 2)) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) (hnat j.factorial)).trans
      ((ha j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) hC))

theorem cmFormalPrimitive_twice_disk [CompleteSpace K]
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (a : ℕ → K) (C M P : ℝ) (hC : 0 ≤ C) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (ha : ∀ n, ‖a n‖ ≤ C * M ^ n)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n) :
    0 < 1 / (M * P) ∧ ∀ q : K, ‖q‖ < 1 / (M * P) →
      Summable (fun n : ℕ => cmFormalPrimitive (cmFormalPrimitive a) n * q ^ n) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  refine ⟨by positivity, ?_⟩
  intro q hq
  have hr : M * P * ‖q‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < M * P)).mp hq
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left C) ?_
  intro n
  rw [norm_mul, norm_pow, mul_pow (M * P) ‖q‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (cmFormalPrimitive_twice_bound hu a C M P hC hM hP ha hf n)
    (pow_nonneg (norm_nonneg _) _)

end Q484.JointCrystal
