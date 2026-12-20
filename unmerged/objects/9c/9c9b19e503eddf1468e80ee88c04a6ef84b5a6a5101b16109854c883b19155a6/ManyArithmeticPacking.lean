import Q484.MovingCompare.Packing
namespace Q484.JointCrystal
open Q484.MovingCompare Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
private theorem packing_slack {u : ℝ} (hu : 2 ≤ u) :
    1 / u^201 ≤ logb 2 (1 + 1 / u^200) := by
  have hu₀ : 0 < u := by linarith
  have ht : 1 / u^200 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have h := log_le_sub_one_of_pos (show 0 < (1 + 1 / u^200)⁻¹ by positivity)
  rw [log_inv] at h
  rw [logb, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  calc
    _ ≤ 1 / u^201 := mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    _ ≤ (1 / u^200) / (1 + 1 / u^200) := by
      rw [show 201 = 200 + 1 by decide, pow_succ, ← div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = 1 - (1 + 1 / u^200)⁻¹ := by
      have hx : 0 < 1 + 1 / u^200 := by positivity
      generalize 1 / u^200 = x at hx ⊢
      field_simp
      ring
    _ ≤ _ := by linarith

theorem many_arithmetic_packing {I H : ℕ}
    {A s d U ρ : ℕ} (ha : 0 < A) (hi : 0 < I)
    (hh : 0 < H) (hd : 0 < d) (hu : 2 ≤ U)
    (hs : (s:ℝ) + logb 2 d ≤ (U:ℝ)/2)
    (size : logb 2 ((A:ℝ)*I*H) ≤
      (s:ℝ) + logb 2 d + 1/(U:ℝ)^201)
    (gap : 7 + 600 * logb 2 U ≤ (s:ℝ) - logb 2 A - 2 * logb 2 (H))
    (rank : (ρ:ℝ) / ((A:ℝ)*I*H) ≤ ((U:ℝ)^500)⁻¹) :
    Packing s d U A I H ρ ∧ d ≤ 2^U ∧ A*I*H+ρ ≤ 2^(2*U) := by
  have hu' : (2:ℝ) ≤ U := by exact_mod_cast hu
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hh
  have hstep : s+1 ≤ U := by
    have hp : 0 ≤ logb 2 d := div_nonneg (log_nonneg hd') hl.le
    exact_mod_cast (show (s:ℝ) + 1 ≤ U by linarith)
  have gain : 7 * log 2 + 600 * log U ≤
      (s:ℝ)*log 2 - log A - 2*log (H) := by
    unfold logb at gap
    have h := mul_le_mul_of_nonneg_right gap hl.le
    simpa only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hl.ne'] using h
  have bound : log ((A:ℝ)*I*H) ≤
      ((s:ℝ) + logb 2 d + 1/(U:ℝ)^201) * log 2 := (div_le_iff₀ hl).mp size
  have vol : (A:ℝ)*I*H ≤
      2^s*d*(1+1/(U:ℝ)^200) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    conv_rhs =>
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow]
    have slack := (le_div_iff₀ hl).mp (packing_slack hu')
    unfold logb at bound
    rw [add_mul, add_mul, div_mul_cancel₀ _ hl.ne'] at bound
    linarith
  have cap : A * I ≤ 2^U := by
    have hsmall : 1/(U:ℝ)^201 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
    have hfull : (A:ℝ)*I*H ≤ (2:ℝ)^U := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
    exact_mod_cast (le_mul_of_one_le_right (show 0 ≤ (A:ℝ)*I by positivity) hh').trans hfull
  have hfull : A*I*H ≤ 2^U := by
    have hsmall : 1/(U:ℝ)^201 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
    have he : (A:ℝ)*I*H ≤ (2:ℝ)^U := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
    exact_mod_cast he
  have hρ : ρ ≤ A*I*H := by
    have r := rank.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    rw [div_le_iff₀ (by positivity),one_mul] at r
    exact_mod_cast r
  refine ⟨⟨ha,hi,hh,hstep,cap,vol,gain,?_⟩,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp rank
  · have hlog : logb 2 d ≤ (U:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) s]
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Real.rpow_natCast] at ht
    exact_mod_cast ht
  · refine (Nat.add_le_add hfull (hρ.trans hfull)).trans ?_
    rw [← two_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
end Q484.JointCrystal

