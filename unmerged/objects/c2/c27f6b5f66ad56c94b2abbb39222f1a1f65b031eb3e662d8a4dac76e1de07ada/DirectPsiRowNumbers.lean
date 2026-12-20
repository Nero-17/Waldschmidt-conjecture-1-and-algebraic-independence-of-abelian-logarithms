import Mathlib
namespace Q484.Signed.Direct
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
theorem psiRowNumbers (n c B : ℕ) (R W price recvHeight A aMax : ℝ)
    (hr : 2 ≤ R) (hw : 1 ≤ W) (hb : (B:ℝ) ≤ W*R^66)
    (hp : price ≤ W * Real.log 2)
    (hf : Real.log ((n.factorial : ℝ)^c) / Real.log 2 ≤ W)
    (hA : A ≤ W) (ha : aMax ≤ W) (hh : recvHeight ≤ W) :
    (B + (price / Real.log 2 + recvHeight) +
      Real.log ((n.factorial : ℝ)^c) / Real.log 2 + A) * Real.log 2 ≤ W*R^70 ∧
    max ((2:ℝ)^B) ((2:ℝ)^recvHeight * (n.factorial:ℝ)^c) ≤ (2:ℝ)^(W*R^70) ∧
    aMax+A ≤ W*R^70 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprice := (div_le_iff₀ hlog).mpr hp
  have hW : W ≤ W*R^66 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
  have h70 : 16*(W*R^66) ≤ W*R^70 := by
    rw [show 70 = 66+4 by decide,pow_add,← mul_assoc W (R^66),mul_comm (16:ℝ)]
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 4
    norm_num at h4
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  refine ⟨?_,max_le ?_ ?_,by linarith⟩
  · refine (mul_le_mul_of_nonneg_right (show
      (B:ℝ) + (price / Real.log 2 + recvHeight) +
      Real.log ((n.factorial : ℝ)^c) / Real.log 2 + A ≤ 5*(W*R^66) by linarith) hlog.le).trans ?_
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) hl).trans (by linarith)
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hn : 0 < (n.factorial:ℝ)^c := by positivity
    have he : (2:ℝ)^(Real.log ((n.factorial:ℝ)^c) / Real.log 2) = (n.factorial:ℝ)^c := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        mul_div_cancel₀ _ hlog.ne',Real.exp_log hn]
    calc
      _ = (2:ℝ)^(recvHeight + Real.log ((n.factorial:ℝ)^c) / Real.log 2) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),he]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
#print axioms psiRowNumbers
end Q484.Signed.Direct
