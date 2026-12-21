import Mathlib

namespace Q484.N22Disk

theorem growth {q : ℕ} (hq : 1 < q) (M : ℕ → ℝ) (h0 : M 0 = 1)
    (hr : ∀ n, 0 < n → M n ≤ (q : ℝ) * M (n / q)) (n : ℕ) (hn : 0 < n) :
    M n ≤ (q : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine (hr n hn).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    by_cases hz : n / q = 0
    · rw [hz, h0]
      exact_mod_cast Nat.succ_le_of_lt hn
    · refine (ih _ (Nat.div_lt_self hn hq) (Nat.pos_of_ne_zero hz)).trans ?_
      exact_mod_cast Nat.mul_div_le n q

theorem converges {K : Type*} [NormedField K] [CompleteSpace K] {q : ℕ} (hq : 1 < q)
    (M : ℕ → ℝ) (h0 : M 0 = 1) (hr : ∀ n, 0 < n → M n ≤ (q : ℝ) * M (n / q))
    (a : ℕ → K) (ha : ∀ n, ‖a n‖ ≤ M n) {z : K} (hz : ‖z‖ < 1) :
    Summable (fun n => a n * z ^ n) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * ‖z‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖‖z‖‖ < 1 by simpa using hz)
  apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (q : ℝ) * ((n : ℝ) * ‖z‖ ^ n)) (hs.mul_left _)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((ha n).trans (growth hq M h0 hr n hn)) (by positivity)

end Q484.N22Disk
