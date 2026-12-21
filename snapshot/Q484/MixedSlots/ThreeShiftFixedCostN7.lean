import Q484.MixedSlots.ThreeShiftFixedDenN7
import Q484.CrystalFull.DescendThreeLedgerN7

namespace Q484.MixedSlots

theorem threeShiftFixedCostN7 {α : Type} (sample : Finset α)
    {c n N deg : ℕ} {Z b H cost L M total : ℝ}
    (h : 1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
      1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
      Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z)
    (hlog : Real.log (n:ℝ) ≤ Real.log ((sample.card.factorial^c : ℕ):ℝ) + cost)
    (hL : L ≤ Real.log (1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1))) +
      Real.log 2 + b + sample.card * H)
    (ledger : total = Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) +
      Real.log (Real.exp (L+cost)) + deg * Real.log M) :
    total ≤ 3 * Z * Real.log 2 + 2 * cost +
      deg * Real.log ((12*N^4:ℕ):ℝ) + deg * Real.log M := by
  have hf := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h.2.2.2
  have hp := Real.log_le_log (by positivity) h.2.2.1
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hp
  rw [Nat.cast_pow] at hlog
  rw [ledger, Real.log_exp]
  linarith only [hf, hp, hlog, hL, h.2.1]

#print axioms threeShiftFixedCostN7
end Q484.MixedSlots
