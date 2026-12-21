import JZCMDeriv
import JSCMDisk
open Filter Finset
namespace Q484.JointCrystal

theorem cmHpLog_exp_disk {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    (hu : ∀ u v : K, ‖u+v‖ ≤ max ‖u‖ ‖v‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P^n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y b g q : K,
      ‖x‖ ≤ M → ‖y‖ ≤ M → ‖b‖ ≤ M → ‖g/2‖ ≤ M → ‖q‖ < r →
      Summable (fun n => cmHpLog x y b g n * q^n) ∧
      ∀ ε : K, ‖ε‖ ≤ 1 →
        Summable (fun n : ℕ =>
          (ε * (∑' j, cmHpLog x y b g j * q^j))^n / (n.factorial : K)) := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hp : 0 < P := zero_lt_one.trans_le hP
  refine ⟨1 / (M*P*P), by positivity, ?_⟩
  intro x y b g q hx hy hb hg hq
  have hsmall : M*P*‖q‖*P < 1 := by
    rw [mul_right_comm (M*P), mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < M*P*P)).mp hq
  have hr : M*P*‖q‖ < 1 :=
    (le_mul_of_one_le_right (by positivity) hP).trans_lt hsmall
  have hterm (n : ℕ) : ‖cmHpLog x y b g n * q^n‖ ≤ (M*P*‖q‖)^n := by
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (cmHpLog_bound hu x y b g M P hM hP hx hy hb hg hf n)
      (pow_nonneg (norm_nonneg _) _)
  have hs : Summable (fun n => cmHpLog x y b g n * q^n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr) hterm
  refine ⟨hs, ?_⟩
  intro ε hε
  have partialBound (n : ℕ) : ‖∑ j ∈ range n, cmHpLog x y b g j * q^j‖ ≤ M*P*‖q‖ := by
    induction n with
    | zero => rw [sum_range_zero, norm_zero]; positivity
    | succ n ih =>
      rw [sum_range_succ]
      refine (hu _ _).trans (max_le ih ?_)
      cases n with
      | zero => simp only [cmHpLog, zero_mul, norm_zero]; positivity
      | succ n =>
        refine (hterm (n+1)).trans ?_
        rw [pow_succ]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr.le)
  have hsum : ‖∑' j, cmHpLog x y b g j * q^j‖ ≤ M*P*‖q‖ :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat.norm (Eventually.of_forall partialBound)
  have he : ‖ε * (∑' j, cmHpLog x y b g j * q^j)‖ ≤ M*P*‖q‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε).trans hsum
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) hsmall) ?_
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he n) (hf n) (norm_nonneg _) (by positivity)
end Q484.JointCrystal
