import Mathlib

namespace Q484.AddChange

/- Q484 lines 854–862. In one frame w is the positive norm of the frame,
not its square. The local Lipschitz bound is for log w. -/
theorem frame_power_comparison {X : Type*} [PseudoMetricSpace X]
    (w : X → ℝ) (x y : X) (M : ℕ) (hM : 0 < M) (L c : ℝ) (hL : 0 ≤ L)
    (hx : 0 < w x) (hy : 0 < w y)
    (hlip : |Real.log (w x) - Real.log (w y)| ≤ L * dist x y)
    (hr : dist x y ≤ c / (M : ℝ)) :
    w x ^ M ≤ Real.exp (L * c) * w y ^ M ∧
    w y ^ M ≤ Real.exp (L * c) * w x ^ M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have bound : |Real.log (w x) - Real.log (w y)| * M ≤ L * c := by
    calc
      _ ≤ L * dist x y * M := mul_le_mul_of_nonneg_right hlip hm.le
      _ = L * (dist x y * M) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).mp hr) hL
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (h : (Real.log a - Real.log b) * M ≤ L * c) :
      a ^ M ≤ Real.exp (L * c) * b ^ M := by
    apply (Real.log_le_log_iff (pow_pos ha M)
      (mul_pos (Real.exp_pos _) (pow_pos hb M))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hb M).ne',
      Real.log_exp, Real.log_pow, Real.log_pow]
    linarith
  constructor
  · exact aux _ _ hx hy ((mul_le_mul_of_nonneg_right (le_abs_self _) hm.le).trans bound)
  · apply aux _ _ hy hx
    rw [← abs_sub_comm (Real.log (w y)) (Real.log (w x))] at bound
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hm.le).trans bound

theorem frame_submean_square {X : Type*} [PseudoMetricSpace X]
    (w : X → ℝ) (x y : X) (M : ℕ) (hM : 0 < M) (L c : ℝ) (hL : 0 ≤ L)
    (hx : 0 < w x) (hy : 0 < w y)
    (hlip : |Real.log (w x) - Real.log (w y)| ≤ L * dist x y)
    (hr : dist x y ≤ c / (M : ℝ)) (f : ℂ) :
    (‖f‖ * w x ^ M) ^ 2 ≤ Real.exp (2 * L * c) * (‖f‖ * w y ^ M) ^ 2 := by
  have h := (frame_power_comparison w x y M hM L c hL hx hy hlip hr).1
  have ht := mul_le_mul_of_nonneg_left h (norm_nonneg f)
  calc
    _ ≤ (‖f‖ * (Real.exp (L * c) * w y ^ M)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_pos hx M).le) ht 2
    _ = _ := by
      rw [show 2 * L * c = L * c + L * c by ring, Real.exp_add]
      ring

end Q484.AddChange
