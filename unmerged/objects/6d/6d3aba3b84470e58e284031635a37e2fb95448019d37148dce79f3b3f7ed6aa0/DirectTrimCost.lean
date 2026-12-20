import Q484.HeightFull.ChosenLiftCost
namespace Q484.HeightGrid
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
  calc
    _ ≤ ρ^64 * ρ^64 * ρ^64 := by gcongr
    _ = _ := by ring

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
#print axioms chosen_trim_cost
end Q484.HeightGrid
