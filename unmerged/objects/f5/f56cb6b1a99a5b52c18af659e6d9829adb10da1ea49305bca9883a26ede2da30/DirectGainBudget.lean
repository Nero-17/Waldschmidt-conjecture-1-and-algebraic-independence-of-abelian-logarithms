import Q484.SignedFull.DirectGridRawBudget

namespace Q484.Signed.Direct
open Real

def gridGain (charge bad slots tailBits : ℝ) : ℝ :=
  max 1 (max charge (max bad (slots+1+tailBits)))

theorem gridGain_budget {rad rank : ℝ} (hr : 8 ≤ rad) (hrank : rank ≤ rad)
    (charge bad slots tailBits gain : ℝ) (hg₀ : gridGain charge bad slots tailBits ≤ gain) :
    0 < gain ∧ 2 ≤ rad ∧ rad ^ (-(1:ℝ)) * rank < 2 ∧
    charge ≤ gain * rad ^ ((1:ℝ)-1) ∧ bad ≤ gain * rad ^ ((1:ℝ)-1) ∧
    -(gain * rad ^ (1:ℝ)) + gain * rad ^ ((1:ℝ)-1) + slots + 1 ≤ -tailBits ∧
    -(gain * rad ^ (5:ℝ)) + gain * rad ^ ((1:ℝ)+1+2) + 2 * gain * rad ^ ((1:ℝ)-1)
      + slots + 1 ≤ -tailBits := by
  unfold gridGain at hg₀
  have h₀ : 1 ≤ gain := (le_max_left _ _).trans hg₀
  have hc : charge ≤ gain := le_trans (le_max_left _ _) ((le_max_right _ _).trans hg₀)
  have hb : bad ≤ gain := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hg₀))
  have hs : slots+1+tailBits ≤ gain :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hg₀))
  have hg : 0 < gain := by linarith
  have hrad : 0 < rad := by linarith
  have hg8 := mul_le_mul_of_nonneg_left hr hg.le
  have hp : 1 ≤ rad^4 := one_le_pow₀ (by linarith)
  have h4 := mul_le_mul_of_nonneg_left hp hg.le
  have h5 := mul_le_mul_of_nonneg_left hr (show 0 ≤ gain * rad^4 by positivity)
  have hinv := mul_le_mul_of_nonneg_left hrank (inv_nonneg.mpr hrad.le)
  rw [inv_mul_cancel₀ hrad.ne'] at hinv
  rw [Real.rpow_neg hrad.le,Real.rpow_one,sub_self,Real.rpow_zero,mul_one,
    show (1:ℝ)+1+2 = 4 by norm_num,
    show rad ^ (4:ℝ) = rad ^ (4:ℕ) by simpa using Real.rpow_natCast rad 4,
    show rad ^ (5:ℝ) = rad ^ (5:ℕ) by simpa using Real.rpow_natCast rad 5]
  exact ⟨hg,by linarith,by linarith,hc,hb,by linarith,by linarith⟩

#print axioms gridGain_budget
end Q484.Signed.Direct

