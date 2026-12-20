import Q484.SignedFull.ActualTailNodeArch

namespace Q484.HeightGrid
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem chosen_odd_fee {N c : ℕ} {ρ : ℝ} (hr : 2 ≤ ρ)
    (hn : (N:ℝ) ≤ ρ^64) (hc : (c:ℝ) ≤ ρ^64) :
    1 + c * (((N:ℝ)+1)^c * (((N:ℝ)+1)^c + 1)) ≤ (2:ℝ)^(ρ^192) := by
  have hp : 1 ≤ ρ := by linarith
  have h₁ : 4 ≤ ρ^64 := by
    have h₂ : (2:ℝ)^2 ≤ ρ^2 := pow_le_pow_left₀ (by norm_num) hr _
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans (h₂.trans (pow_le_pow_right₀ hp (by decide)))
  have hN : (N:ℝ)+1 ≤ (2:ℝ)^N := by exact_mod_cast Nat.lt_two_pow_self (n:=N)
  have hC : (c:ℝ)+1 ≤ (2:ℝ)^c := by exact_mod_cast Nat.lt_two_pow_self (n:=c)
  let x := ((N:ℝ)+1)^c
  have hx : 1 ≤ x := one_le_pow₀ (by simp)
  have hx' : x ≤ (2:ℝ)^(N*c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hN _
  calc
    _ ≤ 2*x^2 + c * (x * (x+x)) := by
      have ht : 1 ≤ 2*x^2 := by linarith [one_le_pow₀ hx (n:=2)]
      change 1 + c * (x * (x+1)) ≤ _
      gcongr
    _ = ((c:ℝ)+1)*2*x^2 := by ring
    _ ≤ (2:ℝ)^c * 2 * ((2:ℝ)^(N*c))^2 := by gcongr
    _ = (2:ℝ)^(c+1+N*c*2) := by rw [pow_add,pow_succ (2:ℝ) c,pow_mul (2:ℝ) (N*c)]
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have ht := mul_le_mul hn hc (by positivity) (by linarith)
      have hu : ρ^192 = ρ^64 * ρ^64 * ρ^64 := by ring
      rw [hu]
      nlinarith only [hc,ht,h₁,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (ρ^64)),sq_nonneg (ρ^64-1)]

theorem chosen_odd_arch_cost {N c : ℕ} {ρ a : ℝ} (hr : 2 ≤ ρ)
    (hn : (N:ℝ) ≤ ρ^64) (hc : (c:ℝ) ≤ ρ^64) (ha : 0 ≤ a) :
    (2:ℝ)^a + c * (((N:ℝ)+1)^c * ((2:ℝ)^a * ((N:ℝ)+1)^c + 1)) ≤
      (2:ℝ)^(a + ρ^192) :=
  Q484.ReceivingFull.actual_tail_coefficient_price N c a _ _ (chosen_odd_fee hr hn hc)
    (by rw [max_eq_right ha])

end Q484.HeightGrid
