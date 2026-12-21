import Q484.JointCrystal.PairWindowErrorN7

namespace Q484.MovingCompare

/-- H bounds the logarithm of the full operator before localization.
    A absorbs the number of factors and is independent of the cutoff. -/
theorem pairWindowPrecisionN7 {n : ℕ} {H ε P Rs A T' : ℝ}
    (hH : 0 ≤ H) (hε : 0 ≤ ε) (hP : 0 ≤ P) (hRs : 2 ≤ Rs)
    (hA : 0 ≤ A) (hT : A + 3 ≤ T')
    (hfull : (n:ℝ) * (H + 2) ≤ P * Rs ^ A)
    (hcut : ε ≤ (2:ℝ)^(-(P * Rs ^ T'))) :
    (n:ℝ) * ε * (Real.exp H + ε)^(n - 1) ≤ (2:ℝ)^(-3*P) := by
  have hpos : 0 < Rs := by linarith
  have hone : 1 ≤ Rs := by linarith
  have ha := Real.one_le_rpow hone hA
  have hg : Rs ^ A * 8 ≤ Rs ^ T' := by
    have hc : (8:ℝ) ≤ Rs ^ (3:ℕ) := by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hRs 3 using 1 <;> norm_num
    calc
      _ ≤ Rs ^ A * Rs ^ (3:ℕ) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Rs ^ (A + 3) := by rw [Real.rpow_add hpos]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hone hT
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    convert h using 1 <;> norm_num
  have hs : 2 * (P * Rs ^ A) ≤ P * Rs ^ T' - 3*P := by
    linarith only [mul_le_mul_of_nonneg_left hg hP, mul_le_mul_of_nonneg_left ha hP, hP]
  have hb : (n:ℝ) * (H + 2) ≤ (P * Rs ^ T' - 3*P) * Real.log 2 := by
    refine hfull.trans ?_
    have hn : 0 ≤ P * Rs ^ T' - 3*P := le_trans (by positivity) hs
    exact le_trans (by linarith only [hs] :
      P * Rs ^ A ≤ (P * Rs ^ T' - 3*P) * (1/2)) (mul_le_mul_of_nonneg_left hlo hn)
  simpa only [Nat.cast_one, mul_one, one_mul] using
    (pairWindowErrorN7 (d := 1) (m₀ := 1) (C := H) (n := n) (P := P)
      (T := P * Rs ^ T') hH hε (by positivity) hcut
      (by simpa only [Nat.cast_one, mul_one, one_mul] using hb))

#print axioms pairWindowPrecisionN7
end Q484.MovingCompare
