import Mathlib
namespace Q484.HeightFull
open Filter Topology
theorem chainCanonicalHeight {G : Type*} [AddCommGroup G] (h : G → ℝ) (C : ℝ)
    (bound : ∀ a b, |h (a+b) + h (a-b) - 2 * (h a + h b)| ≤ C) :
    ∃ H : G → ℝ, (∀ a b, H (a+b) + H (a-b) = 2 * H a + 2 * H b) ∧
      ∀ a, |h a - 2 * H a| ≤ (C + |h 0|) / 3 := by
  let f (a : G) (n : ℕ) := (1/4 : ℝ)^n * h ((2^n : ℕ) • a)
  have hr : (1/4 : ℝ) < 1 := by norm_num
  have step (a : G) (n : ℕ) :
      dist (f a n) (f a (n+1)) ≤ ((C + |h 0|)/4) * (1/4 : ℝ)^n := by
    let z := (2^n : ℕ) • a
    have hb := bound z z
    rw [sub_self] at hb
    have hz : (2^(n+1) : ℕ) • a = z + z := by rw [pow_succ',mul_smul,two_smul]
    rw [dist_comm,Real.dist_eq]
    unfold f
    rw [hz,pow_succ]
    change |(1/4 : ℝ)^n * _ * h (z+z) - (1/4 : ℝ)^n * h z| ≤ _
    rw [show (1/4 : ℝ)^n * (1/4) * h (z+z) - (1/4 : ℝ)^n * h z =
      ((1/4 : ℝ)^n/4) * (h (z+z) - 4*h z) by ring, abs_mul,abs_of_pos (by positivity : 0 < (1/4 : ℝ)^n/4)]
    have he : |h (z+z) - 4*h z| ≤ C + |h 0| := by
      rw [abs_le] at hb ⊢
      constructor <;> linarith [le_abs_self (h 0),neg_le_abs (h 0)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1/4 : ℝ)^n/4)).trans_eq (by ring)
  choose g hg using fun a => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (step a))
  refine ⟨fun a => g a / 2,?_,?_⟩
  · intro a b
    have ht := (((hg (a+b)).add (hg (a-b))).sub (((hg a).add (hg b)).const_mul 2)).abs
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) hr).mul_const C
    have hd := le_of_tendsto_of_tendsto' ht hz (by
      intro n
      dsimp only [f]
      rw [smul_add,smul_sub,← mul_add,← mul_add, mul_left_comm (2:ℝ),← mul_sub,abs_mul,
        abs_of_pos (by positivity : 0 < (1/4 : ℝ)^n)]
      exact mul_le_mul_of_nonneg_left (bound _ _) (by positivity))
    rw [zero_mul,abs_nonpos_iff] at hd
    linarith
  · intro a
    have he := dist_le_of_le_geometric_of_tendsto₀ _ _ hr (step a) (hg a)
    rw [Real.dist_eq] at he
    simp only [f,pow_zero,one_smul,one_mul] at he
    rw [show 2 * (g a / 2) = g a by ring]
    exact he.trans_eq (by ring)
#print axioms chainCanonicalHeight
end Q484.HeightFull
