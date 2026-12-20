import Q484.HeightFull.ChosenLiftCost
namespace Q484.HeightGrid
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem chosen_factorial_cost {N c : ℕ} {ρ : ℝ} (hr : 2 ≤ ρ)
    (hn : (N:ℝ) ≤ ρ^64) (hc : (c:ℝ) ≤ ρ^64) :
    (N.factorial:ℝ)^c ≤ (2:ℝ)^(ρ^192) := by
  have hp : 0 ≤ ρ := by linarith
  have h : (N.factorial:ℝ) ≤ ((2:ℝ)^N)^N := by
    exact_mod_cast (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) N)
  refine (pow_le_pow_left₀ (by positivity) h c).trans ?_
  rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [←mul_assoc]
  calc
    (N:ℝ)*N*c ≤ ρ^64 * ρ^64 * ρ^64 := mul_le_mul (mul_le_mul hn hn (by positivity) (by positivity)) hc (by positivity) (by positivity)
    _ = ρ^192 := by ring

theorem chosen_trim_cost {p N c B : ℕ} [Fact p.Prime] {ρ W recvHeight : ℝ}
    (hr : 2 ≤ ρ) (hn : (N:ℝ) ≤ ρ^64) (hc : (c:ℝ) ≤ ρ^64)
    (hb : (B:ℝ) ≤ W) (hv : recvHeight ≤ W) :
    let M := W + ρ^192
    0 ≤ M ∧ max ((2:ℝ)^B) ((2:ℝ)^recvHeight * (N.factorial:ℝ)^c) ≤ (2:ℝ)^M ∧
    Real.logb 2 ((p^(2*⌈M / (Real.log p / Real.log 2)⌉₊) : ℕ) : ℝ) ≤
      2*M+2*Real.logb 2 p := by
  intro M
  have hw : 0 ≤ W := (Nat.cast_nonneg B).trans hb
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨hm,max_le ?_ ?_,chosen_lift_cost p M hm⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hb.trans (le_add_of_nonneg_right (by positivity)))
  · unfold M
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv)
      (chosen_factorial_cost hr hn hc) (by positivity) (by positivity)
theorem chosen_trim_den_cost {p m da dw de dout din : ℕ} [Fact p.Prime]
    {ρ C : ℝ} (hr : 2 ≤ ρ) (hm : 1 ≤ (m:ℝ))
    (hp : Real.logb 2 p ≤ (m:ℝ)*ρ^C)
    (hrest : Real.logb 2 (da:ℝ) + Real.logb 2 (dw:ℝ) + Real.logb 2 (de:ℝ) +
      Real.logb 2 (dout:ℝ) + Real.logb 2 (din:ℝ) ≤ (m:ℝ)*ρ^C) :
    let M := (m:ℝ)*ρ^C + ρ^192
    Real.logb 2 ((da * p^(2*⌈M / (Real.log p / Real.log 2)⌉₊) : ℕ):ℝ) +
      Real.logb 2 (dw:ℝ) + Real.logb 2 (de:ℝ) +
      Real.logb 2 (dout:ℝ) + Real.logb 2 (din:ℝ) ≤ (m:ℝ)*ρ^(max C 192+5) := by
  intro M
  have hρ : 1 ≤ ρ := by linarith
  have hρ' : 0 < ρ := by linarith
  have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ (le_max_left C 192)) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have h2 : ρ^192 ≤ (m:ℝ)*ρ^(max C 192) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hm)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hρ
    norm_num
    exact le_max_right _ _
  have h3 : 7 ≤ ρ^(5:ℝ) := by
    exact le_trans (by norm_num : (7:ℝ) ≤ (2:ℝ)^(5:ℝ)) (Real.rpow_le_rpow (by norm_num) hr (by norm_num))
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m:ℝ)*ρ^(max C 192) by positivity)
  have hl := chosen_lift_cost p M (by unfold M; positivity)
  rw [Nat.cast_mul, Real.rpow_add hρ', ← mul_assoc (m:ℝ)]
  by_cases h : da = 0
  · simp only [h, Nat.cast_zero, zero_mul, Real.logb_zero] at hrest ⊢
    linarith only [h1,hrest,h4,show 0 ≤ (m:ℝ)*ρ^(max C 192) by positivity]
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  rw [Real.logb_mul (by positivity) (by positivity)]
  unfold M at hl ⊢
  linarith only [h1,h2,h4,hp,hrest,hl]
#print axioms chosen_trim_den_cost
#print axioms chosen_trim_cost
end Q484.HeightGrid
