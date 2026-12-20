import Q484.SignedFull.ActualTailNodePrices
namespace Q484.ReceivingFull
set_option maxHeartbeats 2600000

theorem actual_tail_coefficient_price (n c : ℕ) (a fee B : ℝ)
    (hc : 1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^fee)
    (ha : max 0 a + fee ≤ B) :
    (2:ℝ)^a + c * (((n:ℝ)+1)^c * ((2:ℝ)^a * ((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^B := by
  let x := (2:ℝ)^(max 0 a)
  have hx : 1 ≤ x := Real.one_le_rpow (by norm_num) (le_max_left _ _)
  have hxa : (2:ℝ)^a ≤ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (show 0 ≤ x by linarith))
  calc
    _ ≤ x + c * (((n:ℝ)+1)^c * (x * ((n:ℝ)+1)^c + x)) := by gcongr
    _ = _ := by ring

theorem actual_tail_lift_price (n q B : ℕ) (H M P price : ℝ)
    (hq : 1 < q) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hh : H ≤ B * Real.log 2) (hb : (2:ℝ)^B ≤ (2:ℝ)^M)
    (hs : Real.log n + 2 * ((3*M+40*P) * Real.log 2 + 4 * Real.log q) ≤ price * Real.log 2) :
    let e := ⌈M/(Real.log q / Real.log 2)⌉₊
    let m := 2*e + ⌈40*P/(Real.log q / Real.log 2)⌉₊+1
    (n:ℝ) * (Real.exp H * (q:ℝ)^m / (q:ℝ)^e)^2 ≤ (2:ℝ)^price := by
  intro e m
  have hq₁ : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hl := Real.log_pos hq₁
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hu (a : ℝ) (ha : 0 ≤ a) :
      (⌈a / (Real.log q / Real.log 2)⌉₊:ℝ) * Real.log q ≤ a*Real.log 2 + Real.log q := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ a / (Real.log q / Real.log 2) by positivity)
    rw [div_div_eq_mul_div] at hc
    have hc' := (lt_div_iff₀ hl).mp (show (⌈a / (Real.log q / Real.log 2)⌉₊:ℝ) - 1 <
      a*Real.log 2/Real.log q by rw [div_div_eq_mul_div]; linarith)
    linarith
  have hm : (m:ℝ)*Real.log q ≤ (2*M+40*P)*Real.log 2+4*Real.log q := by
    unfold m e
    push_cast
    linarith [hu M hM, hu (40*P) (by positivity)]
  rw [← Real.rpow_natCast] at hb
  have hb' : (B:ℝ) ≤ M := le_of_not_gt (fun h => (not_lt_of_ge hb) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h))
  have hH := hh.trans (mul_le_mul_of_nonneg_right hb' h₂.le)
  by_cases hn : n = 0
  · simp [hn, Real.rpow_nonneg]
  have hn₀ : 0 < (n:ℝ) := by positivity
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num)]
  push_cast
  linarith [show 0 ≤ (e:ℝ)*Real.log q by positivity]
#print axioms actual_tail_lift_price
end Q484.ReceivingFull
