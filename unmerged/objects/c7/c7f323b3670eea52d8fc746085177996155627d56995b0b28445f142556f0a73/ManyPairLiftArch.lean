import Q484.CompareFull.ReceiveLiftCost
import Q484.CompareFull.ReceiveThreshold
namespace Q484.JointCrystal
open Q484.CompareFull Q484.Local
set_option maxHeartbeats 1500000

theorem manyPairLiftArch {F I : Type} [Field F] [NumberField F] [Fintype I]
    {p : ℕ} {P H B R : ℝ} (hp : 1 < p) (hB : 1 ≤ B)
    (hR : 200+16*Real.log p ≤ R)
    (hH : H ≤ B) (hP : P ≤ B) (ht : ballThreshold F ≤ B)
    (hi : (Fintype.card I:ℝ) ≤ (2:ℝ)^B) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    let X := (Fintype.card I : ℝ)*(Real.exp (ballThreshold F)*(p:ℝ)^m/(p:ℝ)^e)^2
    (2:ℝ)^B + X ≤ (2:ℝ)^(B*R) := by
  have h0 := zero_le_one.trans hB
  have hi' : Real.log (Fintype.card I : ℝ) ≤ B := by
    rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)).eq_or_lt with h|h
    · rw [← h,Real.log_zero]; exact h0
    · refine (Real.log_le_log h hi).trans ?_
      rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
      exact mul_le_of_le_one_right h0 (by linarith [Real.log_two_lt_d9])
  have hb : (100+8*Real.log p)*B ≤ B*R*Real.log 2 := by
    have hr0 : 0 ≤ R := by linarith [Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.le)]
    have h : 100+8*Real.log p ≤ R*Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hr0]
    linarith only [mul_le_mul_of_nonneg_right h h0]
  exact (receiveLiftCost hp hB hH ht hi' hP h0 hb).2

#print axioms manyPairLiftArch
end Q484.JointCrystal
