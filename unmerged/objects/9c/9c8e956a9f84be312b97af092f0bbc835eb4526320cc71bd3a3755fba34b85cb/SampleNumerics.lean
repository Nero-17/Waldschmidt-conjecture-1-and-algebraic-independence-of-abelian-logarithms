import Q484.MixedFull.CorrectionNumerics
import Q484.MixedFull.SampleScalar

namespace Q484.Mixed
open Q484.Local
set_option maxHeartbeats 3000000

theorem sampleNumerics (n c : ℕ) (capacity Hbudget recvHeight aMax cost recv arch : ℝ)
    (ha : 0 ≤ aMax) :
    let B := ⌈capacity / Real.log 2⌉₊
    let A := (2*(c:ℝ)+2)*((n:ℝ)+c+1)
    ((B:ℝ) + Hbudget + c*(n:ℝ)^2 + A) * Real.log 2 ≤ cost →
    max (B:ℝ) (recvHeight+c*(n:ℝ)^2) ≤ recv →
    aMax + A ≤ arch →
    capacity ≤ (B:ℝ) * Real.log 2 ∧
    0 ≤ A ∧
    1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
    ((B:ℝ) + Hbudget + Real.log ((n.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (n.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch := by
  intro B A hc hr hu
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp := sampleCorrectionPow n c
  have hf := sampleFactorialLog n c
  refine ⟨(div_le_iff₀ hl).mp (Nat.le_ceil _),by unfold A; positivity,hp,?_,?_,
    correctionArchBound n c _ A _ ha hp hu⟩
  · exact (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hf) le_rfl) hl.le).trans hc
  · exact correctedRateBound B n c _ _ (max_le_iff.mp hr).1
      ((add_le_add le_rfl hf).trans (max_le_iff.mp hr).2)

#print axioms sampleNumerics
end Q484.Mixed

