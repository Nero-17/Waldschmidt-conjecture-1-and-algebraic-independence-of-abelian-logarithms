import Q484.SignedFull.DirectOddLiftCost
import Q484.SignedFull.DirectTrimCost

namespace Q484.Signed.Direct
open Q484.Local Q484.HeightGrid
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem oddJointCost (F Y : Type) [Field F] [NumberField F] [Fintype Y]
    {N c q : ℕ} {ρ M P : ℝ} (hr : 2 ≤ ρ)
    (hn : (N:ℝ) ≤ ρ^64) (hc : (c:ℝ) ≤ ρ^64)
    (hq : 1 < q) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (B B₁ : ℕ) (Hbudget Hbudget₁ A bits : ℝ) :
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let costT := (2*(B₁:ℝ) + Hbudget₁ + Real.log ((N.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    let costU := (B + Hbudget + Real.log ((N.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    let bound := (B:ℝ) + 2*B₁ + Hbudget + Hbudget₁ + 2*A + 2*ρ^192 + 1 +
      (4*M + 80*P + 8*Real.logb 2 q + Real.logb 2 (Fintype.card Y) +
        2 * (ballThreshold F / Real.log 2))
    (costU + (costT + costLift + Real.log 2)) / Real.log 2 ≤ bound ∧
    (costU + (costT + costLift + Real.log 2)) / Real.log 2 + 2*bits ≤ bound + 2*bits := by
  intro e m costT costU archLift costLift bound
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hf : Real.log ((N.factorial:ℝ)^c) / Real.log 2 ≤ ρ^192 := by
    have hp : 0 < (N.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hh := Real.log_le_log (pow_pos hp c) (chosen_factorial_cost hr hn hc)
    rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hh
    exact (div_le_iff₀ hl).mpr hh
  have hL : costLift / Real.log 2 ≤ 4*M + 80*P + 8*Real.logb 2 q +
      Real.logb 2 (Fintype.card Y) + 2 * (ballThreshold F / Real.log 2) :=
    (oddLiftCost F Y q M P hq hM hP).2.1
  suffices ht : (costU + (costT + costLift + Real.log 2)) / Real.log 2 ≤ bound from
    ⟨ht, add_le_add ht le_rfl⟩
  unfold costU costT bound
  simp only [add_div, mul_div_cancel_right₀ _ hl.ne', div_self hl.ne']
  linarith only [hf,hL]

#print axioms oddJointCost
end Q484.Signed.Direct
