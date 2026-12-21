import JE19Asymptotic

namespace Q484.Tensor
open Filter Asymptotics

theorem ceilSquareF19 {m : ℕ → ℕ} {D : ℕ → ℝ} {a : ℝ}
    (hm : Tendsto m atTop atTop)
    (hD : (fun j => D j ^ (2 * a)) =o[atTop] (fun j => (m j : ℝ))) :
    ∀ᶠ j in atTop, ⌈(m j : ℝ) * D j ^ (2 * a)⌉₊ ≤ (m j)^2 ∧
      3 ≤ m j := by
  filter_upwards [hD.bound (show (0 : ℝ) < 1 / 2 by norm_num),
    hm.eventually (eventually_ge_atTop 3)] with j hj hj3
  change ‖D j ^ (2 * a)‖ ≤ (1 / 2 : ℝ) * ‖(m j : ℝ)‖ at hj
  have hmabs : |(m j : ℝ)| = (m j : ℝ) := abs_of_nonneg (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hmabs] at hj
  have hd : D j ^ (2 * a) ≤ (m j : ℝ) :=
    (le_abs_self _).trans (hj.trans (by linarith [Nat.cast_nonneg (α := ℝ) (m j)]))
  refine ⟨Nat.ceil_le.mpr ?_, hj3⟩
  rw [Nat.cast_pow, pow_two]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

theorem directionGrowthF19 {m : ℕ → ℕ} {D : ℕ → ℝ} {a : ℝ}
    (w b : ℕ) (hm : Tendsto m atTop atTop)
    (hD : (fun j => D j ^ (2 * a)) =o[atTop] (fun j => (m j : ℝ))) :
    ∀ᶠ j in atTop,
      2 * ⌈(m j : ℝ) * D j ^ (2 * a)⌉₊ + (w + b + m j) ≤ 2 * (m j)^3 := by
  filter_upwards [ceilSquareF19 hm hD, hm.eventually (eventually_ge_atTop w),
    hm.eventually (eventually_ge_atTop b)] with j hj hw hb
  exact directionScaleE19 hj.1 hj.2 hw hb

end Q484.Tensor
