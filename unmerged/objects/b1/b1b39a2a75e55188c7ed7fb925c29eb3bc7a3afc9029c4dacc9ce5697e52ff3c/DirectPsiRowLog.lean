import Q484.SignedFull.DirectPsiRowCountScale

namespace Q484.Signed.Direct
open Q484.Scales Filter

theorem psiRowLog (r : ℕ) :
    ∀ᶠ x : ℕ in atTop, Real.log ((12*(x^(2*r))^4:ℕ):ℝ) ≤ (smoothR x)^2 := by
  filter_upwards [psiRow_log,eventually_gt_atTop 0,
    smooth_top.eventually (eventually_ge_atTop (Real.log 12)),
    smooth_top.eventually (eventually_ge_atTop (8*(r:ℝ)+1))] with x hx hx0 hc hr
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hc,mul_le_mul_of_nonneg_right hr (smoothR_pos x).le,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg r)]

#print axioms psiRowLog
end Q484.Signed.Direct
