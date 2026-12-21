import JPackSevenCutoff
namespace Q484.PackSeven

theorem weighted_shell_tail {d : ℕ} (S : ℕ → Finset (Fin d → ℤ))
    (c w : ℕ → (Fin d → ℤ) → ℂ) (q H K J W L : ℕ)
    (hbox : ∀ n, ∀ u ∈ S n, ∀ i, -((2^(n+1)*L : ℕ) : ℤ) ≤ u i ∧ u i ≤ ((2^(n+1)*L : ℕ) : ℤ))
    (hL : (4 * (L : ℝ) + 1)^d ≤ (2 : ℝ)^W)
    (hw : ∀ n, ∀ u ∈ S n, ‖w n u‖ ≤ (2 : ℝ)^K * ((2 : ℝ)^J)^n)
    (ha : ∀ n, ∀ u ∈ S n, ‖c n u‖ ≤ (2 : ℝ)^H * (1/4 : ℝ)^q * ((1/2 : ℝ)^q)^n)
    (hbudget : W+K+H+1 ≤ q) (hslope : J+d+1 ≤ q) :
    Summable (fun n => ‖∑ u ∈ S n, w n u * c n u‖) ∧
      (∑' n, ‖∑ u ∈ S n, w n u * c n u‖) ≤ (1/2 : ℝ)^q := by
  refine cutoff_tail _ q (W+K+H) (J+d) (fun n => norm_nonneg _) ?_ hbudget hslope
  intro n
  have hc : ((S n).card : ℝ) ≤ (4 * (L : ℝ) + 1)^d * ((2 : ℝ)^d)^n := by
    exact_mod_cast shell_count (S n) n L (hbox n)
  have hcount := hc.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  calc
    _ ≤ ∑ _u ∈ S n, ((2 : ℝ)^K * ((2 : ℝ)^J)^n) *
          ((2 : ℝ)^H * (1/4 : ℝ)^q * ((1/2 : ℝ)^q)^n) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro u hu
      rw [norm_mul]
      exact mul_le_mul (hw n u hu) (ha n u hu) (norm_nonneg _) (by positivity)
    _ ≤ ((2 : ℝ)^W * ((2 : ℝ)^d)^n) * (((2 : ℝ)^K * ((2 : ℝ)^J)^n) *
          ((2 : ℝ)^H * (1/4 : ℝ)^q * ((1/2 : ℝ)^q)^n)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      rw [pow_add (2 : ℝ) (W+K) H, pow_add (2 : ℝ) W K,
        pow_add (2 : ℝ) J d, mul_pow ((2 : ℝ)^J * 2^d), mul_pow ((2 : ℝ)^J)]
      ring

end Q484.PackSeven
