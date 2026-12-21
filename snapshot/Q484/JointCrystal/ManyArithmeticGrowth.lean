import Q484.JointCrystal.ManyMatrixBound
import Q484.JointCrystal.ManyNodeGrid

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull MvPolynomial
variable {σ : Type}

theorem manyGridValue_bound (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {D : ℕ} (y : ManyNode σ D),
      ‖manyGridValue p y‖ ≤ C * ((D : ℝ) + 1)^N := by
  unfold manyGridValue manyGridValueOver
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖algebraMap ℚ ℂ c‖ + 1, by positivity, 0, ?_⟩
    intro D y
    rw [aeval_C, pow_zero, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  | add p q hp hq =>
    obtain ⟨a,ha,m,hm⟩ := hp
    obtain ⟨b,hb,n,hn⟩ := hq
    refine ⟨a+b, by positivity, max m n, ?_⟩
    intro D y
    rw [map_add, add_mul]
    have h : 1 ≤ (D : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    exact (norm_add_le _ _).trans (add_le_add
      ((hm y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h (le_max_left m n)) ha.le))
      ((hn y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h (le_max_right m n)) hb.le)))
  | mul_X p x hp =>
    obtain ⟨a,ha,m,hm⟩ := hp
    obtain ⟨b,hb,hbound⟩ := manyNodeMatrix_bound 1 1
    refine ⟨a*b, by positivity, m+5, ?_⟩
    intro D y
    rcases x with x | ⟨s,i,j⟩
    · exact x.elim
    rw [map_mul, aeval_X, norm_mul, pow_add, mul_mul_mul_comm a b]
    have hx : ‖manyNodeMatrix ℂ y s i j‖ ≤ b * ((D : ℝ)+1)^5 := by
      simpa using hbound y s i j
    exact mul_le_mul (hm y) hx (norm_nonneg _) (by positivity)

open Filter

theorem manyGridValue_eventually (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ManyNode σ (m^a), ‖manyGridValue p y‖ ≤ Real.exp (m:ℝ) := by
  obtain ⟨C,hC,N,hN⟩ := manyGridValue_bound p
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (a*N)
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))).const_mul (C*2^N)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)] with m hm hm'
  intro y
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h : (m : ℝ)^a + 1 ≤ 2 * (m : ℝ)^a := by linarith [one_le_pow₀ hm1 (n := a)]
  refine (hN y).trans ?_
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h N) hC.le).trans ?_
  change C * 2 ^ N * ((m : ℝ) ^ (a*N) / Real.exp 1 ^ m) < 1 at hm'
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul,
    ← Real.exp_nat_mul, mul_one] at hm'
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact hm'.le

end Q484.JointCrystal
