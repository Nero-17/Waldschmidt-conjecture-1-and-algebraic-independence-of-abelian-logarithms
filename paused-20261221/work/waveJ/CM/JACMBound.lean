import JZCMDeriv

open Filter Finset
namespace Q484.JointCrystal

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem cmHpLog_closed_input
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n) :
    0 < (1/2 : ℝ) / (M*P*P) ∧
    (1/2 : ℝ) / (M*P*P) < 1 / (M*P*P) ∧
    ∀ x y b g q : K, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖b‖ ≤ M → ‖g/2‖ ≤ M →
      ‖q‖ ≤ (1/2 : ℝ) / (M*P*P) →
      Summable (fun n => cmHpLog x y b g n * q^n) ∧
      ‖∑' j, cmHpLog x y b g j * q^j‖ * P ≤ 1/2 ∧
      ‖-(∑' j, cmHpLog x y b g j * q^j)‖ * P ≤ 1/2 := by
  have hm := zero_lt_one.trans_le hM
  have hp := zero_lt_one.trans_le hP
  refine ⟨by positivity, div_lt_div_of_pos_right (by norm_num) (by positivity), ?_⟩
  intro x y b g q hx hy hb hg hq
  have hsmall : M*P*‖q‖*P ≤ 1/2 := by
    rw [mul_right_comm (M*P), mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < M*P*P)).mp hq
  have hr : M*P*‖q‖ < 1 :=
    (le_mul_of_one_le_right (by positivity) hP).trans_lt
      (hsmall.trans_lt (by norm_num))
  have ht (n : ℕ) : ‖cmHpLog x y b g n * q^n‖ ≤ (M*P*‖q‖)^n := by
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (cmHpLog_bound hu x y b g M P hM hP hx hy hb hg hf n) (by positivity)
  have hs : Summable (fun n => cmHpLog x y b g n * q^n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr) ht
  have hpartial (n : ℕ) :
      ‖∑ j ∈ range n, cmHpLog x y b g j * q^j‖ ≤ M*P*‖q‖ := by
    induction n with
    | zero => rw [sum_range_zero, norm_zero]; positivity
    | succ n ih =>
      rw [sum_range_succ]
      refine (hu _ _).trans (max_le ih ?_)
      cases n with
      | zero => simp only [cmHpLog, zero_mul, norm_zero]; positivity
      | succ n =>
        refine (ht (n+1)).trans ?_
        rw [pow_succ]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr.le)
  have hsum : ‖∑' j, cmHpLog x y b g j * q^j‖ ≤ M*P*‖q‖ :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat.norm (Eventually.of_forall hpartial)
  have he := (mul_le_mul_of_nonneg_right hsum hp.le).trans hsmall
  rw [norm_neg]
  exact ⟨hs, he, he⟩

theorem cmHpLog_exp_majorant (P : ℝ) (hp : 0 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n)
    (z : K) (hz : ‖z‖ * P ≤ 1/2) :
    (∀ n : ℕ, ‖z^n / (n.factorial : K)‖ ≤ (1/2 : ℝ)^n) ∧
    Summable (fun n : ℕ => z^n / (n.factorial : K)) := by
  have ht (n : ℕ) : ‖z^n / (n.factorial : K)‖ ≤ (1/2 : ℝ)^n := by
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (norm_nonneg z) n)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz n
  exact ⟨ht, Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)) ht⟩

theorem cmHpLog_closed_both
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n)
    (x y b g q : K) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hb : ‖b‖ ≤ M) (hg : ‖g/2‖ ≤ M) (hq : ‖q‖ ≤ (1/2 : ℝ) / (M*P*P)) :
    ∀ z : K, z = (∑' j, cmHpLog x y b g j * q^j) ∨
      z = -(∑' j, cmHpLog x y b g j * q^j) →
      (∀ n : ℕ, ‖z^n / (n.factorial : K)‖ ≤ (1/2 : ℝ)^n) ∧
      Summable (fun n : ℕ => z^n / (n.factorial : K)) := by
  obtain ⟨_, hpos, hneg⟩ := (cmHpLog_closed_input hu M P hM hP hf).2.2
    x y b g q hx hy hb hg hq
  intro z hz
  apply cmHpLog_exp_majorant P (zero_le_one.trans hP) hf z
  rcases hz with rfl | rfl
  · exact hpos
  · exact hneg

theorem cmHpLog_gauss_decay
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n)
    (x y b g : K) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hb : ‖b‖ ≤ M) (hg : ‖g/2‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ (1/2 : ℝ) / (M*P*P)) :
    (∀ n : ℕ, ‖cmHpLog x y b g n‖ * r^n ≤ (1/2 : ℝ)^n / P) ∧
    Tendsto (fun n : ℕ => ‖cmHpLog x y b g n‖ * r^n) atTop (nhds 0) := by
  have hm := zero_lt_one.trans_le hM
  have hp := zero_lt_one.trans_le hP
  have hsmall : M*P*r*P ≤ 1/2 := by
    rw [mul_right_comm (M*P), mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < M*P*P)).mp hr'
  have hbound (n : ℕ) : ‖cmHpLog x y b g n‖ * r^n ≤ (1/2 : ℝ)^n / P := by
    cases n with
    | zero =>
      simp only [cmHpLog, norm_zero, zero_mul, pow_zero]
      positivity
    | succ n =>
      apply (le_div_iff₀ hp).mpr
      have hpow : P ≤ P^(n+1) := by
        simpa only [pow_one] using
          (pow_le_pow_right₀ hP (show 1 ≤ n + 1 by omega))
      calc
        _ ≤ ((M*P)^(n+1) * r^(n+1)) * P^(n+1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (cmHpLog_bound hu x y b g M P hM hP hx hy hb hg hf (n+1))
            (pow_nonneg hr _)) hpow hp.le (by positivity)
        _ = (M*P*r*P)^(n+1) := by simp only [mul_pow]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall _
  refine ⟨hbound, ?_⟩
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n / P) atTop (nhds 0) := by
    simpa only [zero_div] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num)).tendsto_atTop_zero.div_const P
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) hbound

end Q484.JointCrystal
