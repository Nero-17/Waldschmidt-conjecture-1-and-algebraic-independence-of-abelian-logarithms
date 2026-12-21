import Q484.Scales.Paper
namespace Q484.HeightFull
open Q484.Scales Real Filter
set_option maxHeartbeats 500000
theorem markedHeightScale {m deg : ℕ → ℕ} (h : PaperScale m deg)
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, 0 ≤ C * (1+log ((m n ^ k : ℕ):ℝ)) ∧
      ∀ w : ℕ, 2 ≤ w → C * (1+log ((m n ^ k : ℕ):ℝ)) ≤ smoothR (m n) ^ w := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 2),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (C * (1 + (k:ℝ)))),
    (h.U_R 1 1 zero_lt_one).def zero_lt_one] with n hm hR hR' hu
  change 1 ≤ smoothR (m n) at hR
  change C * (1 + (k:ℝ)) ≤ smoothR (m n) at hR'
  rw [Real.rpow_one,Real.rpow_one,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (smoothR_pos _)] at hu
  have lm : log 2 ≤ log (m n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2' : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx : 1 ≤ X (m n) := (one_le_div h2).mpr lm
  have lx : log (m n:ℝ) ≤ X (m n) := by
    change _ ≤ log (m n:ℝ) / log 2
    exact (le_div_iff₀ h2).mpr (mul_le_of_le_one_right (h2.le.trans lm) h2')
  have hr : log (m n:ℝ) ≤ smoothR (m n) := by
    have hx' : X (m n) ≤ X (m n) ^ (10*1) := by
      simpa using pow_le_pow_right₀ hx (show 1 ≤ 10*1 by decide)
    exact lx.trans (hx'.trans ((Nat.le_ceil _).trans hu))
  rw [Nat.cast_pow,Real.log_pow]
  have lz := h2.le.trans lm
  refine ⟨by positivity,?_⟩
  intro w hw
  calc
    _ ≤ C * ((1+(k:ℝ))*smoothR (m n)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [add_mul,one_mul]
      exact add_le_add hR (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
    _ ≤ smoothR (m n) ^ 2 := by
      rw [← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right hR' (smoothR_pos _).le
    _ ≤ _ := pow_le_pow_right₀ hR hw
#print axioms markedHeightScale
end Q484.HeightFull
