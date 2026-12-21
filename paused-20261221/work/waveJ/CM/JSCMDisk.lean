import Mathlib
open Filter Finset
open scoped Topology
namespace Q484.JointCrystal
variable {F : Type*} [NormedField F]

theorem cm_exp_coeff (t : F) (M R : ℝ) (n : ℕ) (ht : ‖t‖ ≤ M)
    (hf : ‖(n.factorial : F)⁻¹‖ ≤ R^n) :
    ‖(-t)^n / (n.factorial : F)‖ ≤ (M*R)^n := by
  rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg t) ht n) hf (norm_nonneg _)
    (pow_nonneg ((norm_nonneg t).trans ht) n)

theorem cm_disk_limit [CompleteSpace F] (a : ℕ → F) (q : F)
    (C R : ℝ) (hR : 0 ≤ R) (ha : ∀ n, ‖a n‖ ≤ C * R^n) (hr : R * ‖q‖ < 1) :
    Tendsto (fun N => ∑ n ∈ range N, a n * q^n) atTop (𝓝 (∑' n, a n * q^n)) := by
  have hs : Summable (fun n : ℕ => a n * q^n) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (mul_nonneg hR (norm_nonneg q)) hr).mul_left C) ?_
    intro n
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (norm_nonneg q) n)
  exact hs.hasSum.tendsto_sum_nat

theorem cm_exp_disk [CompleteSpace F] (t q : F) (M R : ℝ)
    (ht : ‖t‖ ≤ M) (hR : 0 ≤ R) (hf : ∀ n : ℕ, ‖(n.factorial : F)⁻¹‖ ≤ R^n)
    (hr : M * R * ‖q‖ < 1) :
    Tendsto (fun N => ∑ n ∈ range N, ((-t)^n / (n.factorial : F)) * q^n)
      atTop (𝓝 (∑' n : ℕ, ((-t)^n / (n.factorial : F)) * q^n)) := by
  exact cm_disk_limit (fun n => (-t)^n / (n.factorial : F)) q 1 (M*R)
    (mul_nonneg ((norm_nonneg _).trans ht) hR)
    (fun n => by simpa only [one_mul] using cm_exp_coeff t M R n ht (hf n)) hr
end Q484.JointCrystal
