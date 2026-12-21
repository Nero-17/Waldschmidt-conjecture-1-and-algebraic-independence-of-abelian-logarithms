import Mathlib

open Filter
namespace Q484.Shift

theorem sparse_collision_room (g : ℕ) (hg : 0 < g) (C : ℝ)
    (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, L n ≤ (n : ℝ) ^ ε) :
    ∀ᶠ n : ℕ in atTop, (C * L n ^ (g + 1) + L n ^ 2) * 3 < (n : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hsmall _ (inv_pos.mpr hp), ht.eventually (eventually_gt_atTop
    ((|C| + 1) * 3)), eventually_ge_atTop (1 : ℕ)] with n hl hn hn1
  change (|C| + 1) * 3 < (n : ℝ) at hn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hb : L n ^ (g + 1) ≤ (n : ℝ) := by
    refine (pow_le_pow_left₀ (hL n) hl (g + 1)).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n),
      inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hs : L n ^ 2 ≤ (n : ℝ) := by
    by_cases h : 1 ≤ L n
    · exact (pow_le_pow_right₀ h (show 2 ≤ g + 1 by omega)).trans hb
    · exact (pow_le_one₀ (hL n) (le_of_not_ge h)).trans hn'
  have hc : C * L n ^ (g + 1) ≤ |C| * (n : ℝ) :=
    mul_le_mul (le_abs_self C) hb (pow_nonneg (hL n) _) (abs_nonneg C)
  calc
    _ ≤ (|C| * (n : ℝ) + n) * 3 := mul_le_mul_of_nonneg_right (add_le_add hc hs) (by norm_num)
    _ = ((|C| + 1) * 3) * (n : ℝ) := by ring
    _ < (n : ℝ) * n := mul_lt_mul_of_pos_right hn (by linarith)
    _ = _ := (sq _).symm

end Q484.Shift
