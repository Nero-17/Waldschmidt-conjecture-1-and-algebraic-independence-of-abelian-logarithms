import Q484.SignedFull.DirectRawOrbitSource
namespace Q484.MovingCompare
open Q484.Scales Filter
set_option maxHeartbeats 900000
theorem eventual_word_charges {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀)
    {k : ℕ} (hk : 2 ≤ k) (C : ℕ) :
    ∀ᶠ i in atTop, let m := M i
    let u := auxU k m
    let rad := smoothR m
    let B := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    let W := (m:ℝ)*rad^((C+130:ℕ):ℝ)
    let len := k*(k*(3*2^k))
    ∀ {costL costR archL : ℝ}, costL ≤ B*Real.log 2 → costR ≤ B*Real.log 2 → archL ≤ B →
      (len:ℝ)*(costL+costR) ≤ W*Real.log 2 ∧
      (len:ℝ)*((u:ℝ)+max (max archL B) 0+1) ≤ W := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (3*(((k*(k*(3*2^k))):ℕ):ℝ))),
    (scale.U_R k 1 (show (0:ℝ)<1 by norm_num)).def zero_lt_one] with i hm hr hlen hl
  intro m u rad B W len costL costR archL h₁ h₂ h₃
  have hr₁ : 1 ≤ rad := hr
  have hu : (u:ℝ) ≤ rad := by
    simpa only [Real.rpow_one, Real.norm_eq_abs,Nat.abs_cast,
      abs_of_nonneg (show 0 ≤ smoothR (M i) from zero_le_one.trans hr),one_mul] using hl
  have hb : rad ≤ B := by
    unfold B
    rw [Real.rpow_natCast]
    exact (le_self_pow₀ hr₁ (by omega : C+129 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hm))
  have hB : 0 ≤ B := zero_le_one.trans (hr₁.trans hb)
  have hW : W = B*rad := by
    unfold W B
    rw [Real.rpow_natCast,Real.rpow_natCast, mul_assoc,← pow_succ]
  have h₄ : (len:ℝ)*(3*B) ≤ W := by
    rw [hW,mul_comm B,← mul_assoc,mul_comm (len:ℝ)]
    exact mul_le_mul_of_nonneg_right hlen hB
  constructor
  · have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₄ hlog,show 0 ≤ (len:ℝ)*B*Real.log 2 by positivity]
  · rw [max_eq_right h₃,max_eq_left hB]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hu,hb,hr₁] : (u:ℝ)+B+1 ≤ 3*B)
      (Nat.cast_nonneg _)).trans h₄

#print axioms eventual_word_charges
end Q484.MovingCompare
