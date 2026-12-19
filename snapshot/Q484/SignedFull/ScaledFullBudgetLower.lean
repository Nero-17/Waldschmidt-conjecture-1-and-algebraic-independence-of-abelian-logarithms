import Q484.SignedFull.ScaledFullBudget
namespace Q484.Signed
open Filter Q484.Scales

theorem scaled_full_lower {b d : ℕ} {j : ℕ → ℕ} {a : ℝ}
    (hb : 0 < b) (hj : ∀ᶠ t in atTop, j t < d) (ha : 1 / (b : ℝ) ≤ a) :
    ∀ᶠ t in atTop, 1 / (window b t (j t) : ℝ) ^ (a/3) ≤ scaledFullX b j t := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hc : 0 < Real.log 2 / 20 / 32 :=
    div_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) (by norm_num)
  have hy : Tendsto (fun t => (window b t (j t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (window_top_stages hb hj)
  filter_upwards [hy.eventually (eventually_gt_atTop 1),
    hy.eventually ((isLittleO_log_rpow_atTop (show 0 < a / 12 by positivity)).def hc),
    eventually_ge_atTop 1] with t ht hl ht'
  let y := (window b t (j t) : ℝ)
  let n := (count b t (j t) : ℝ)
  have hy1 : 1 < y := ht
  have hy0 : 0 < y := by linarith
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ count b t (j t) from one_le_pow₀ ht')
  have hn0 : 0 < n := by linarith
  have eq : y = n ^ (4*b : ℕ) := by
    unfold y n window count
    rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_comm (step b (j t))]
  have hpow : n ≤ y ^ (a / 4) := by
    rw [eq, ← Real.rpow_natCast_mul hn0.le]
    apply (Real.rpow_one n).symm.trans_le
    apply Real.rpow_le_rpow_of_exponent_le hn
    push_cast
    linarith [(div_le_iff₀ (show 0 < (b : ℝ) by positivity)).mp ha]
  change ‖Real.log y‖ ≤ Real.log 2 / 20 / 32 * ‖y ^ (a / 12)‖ at hl
  rw [Real.norm_eq_abs, abs_of_pos (Real.log_pos hy1),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy0 _)] at hl
  change 1 / y ^ (a / 3) ≤ Real.log 2 / 20 / (32 * n * Real.log y)
  have hlog := Real.log_pos hy1
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hm := mul_le_mul hpow hl hlog.le (by positivity)
  rw [mul_left_comm, ← Real.rpow_add hy0, show a/4+a/12 = a/3 by ring] at hm
  linarith

end Q484.Signed
