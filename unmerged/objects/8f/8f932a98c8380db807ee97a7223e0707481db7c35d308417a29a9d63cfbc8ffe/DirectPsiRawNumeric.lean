import Q484.SignedFull.DirectPsiRawArch
namespace Q484.Signed.Direct

theorem psiRawNumeric (d D J : ℕ) (H A B Y costD : ℝ)
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hsize : ((D:ℝ)+J)*(A+B+((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : costD ≤ Y/8) :
    costD + psiRawArchPrice d D J H A B ≤ Y*Real.log 2 := by
  have hy : 0 ≤ Y := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (add_nonneg hB hl.le)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) J)
    (add_nonneg hA (mul_nonneg (Nat.cast_nonneg d) hl.le))
  unfold psiRawArchPrice
  linarith only [hHY,hsize,hc,h₁,h₂,
    mul_le_mul_of_nonneg_left (show (1:ℝ)/4 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hy]

theorem psiRawNumeric_zero (d D J : ℕ) (H A B Y : ℝ)
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hsize : ((D:ℝ)+J)*(A+B+((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    psiRawArchPrice d D J H A B ≤ Y*Real.log 2 := by
  simpa only [zero_add] using psiRawNumeric d D J H A B Y 0 hH hHY hsize hA hB (by linarith)

#print axioms psiRawNumeric
#print axioms psiRawNumeric_zero
end Q484.Signed.Direct
