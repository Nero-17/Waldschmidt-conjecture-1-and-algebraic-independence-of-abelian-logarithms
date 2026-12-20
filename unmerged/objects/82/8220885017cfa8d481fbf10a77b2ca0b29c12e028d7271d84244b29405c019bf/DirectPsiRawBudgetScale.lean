import Q484.SignedFull.DirectPsiRowCountScale

namespace Q484.Signed.Direct
open Q484.Scales Filter
set_option maxHeartbeats 900000

theorem psiRawBudgetScale (b a : ℕ) : ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+a+200)
    ∀ (E J bits : ℕ) (G : ℝ), 0 ≤ G → (E:ℝ) ≤ m*R^(b+7) → (J:ℝ) ≤ m*R^(b+7) →
    G+bits*Real.log 2 ≤ m*R^(b+7) →
    (m:ℝ)*R^(b+10) ≤ Y/16 ∧ (bits:ℝ) ≤ Y/32 ∧ Real.log (J.factorial:ℝ) ≤ Y/32 ∧
    ∀ Z : ℝ, Z ≤ R^a → ((E:ℝ)+J)*Z ≤ Y/16 := by
  filter_upwards [psiRow_log,eventually_gt_atTop 0,
    smooth_top.eventually (eventually_ge_atTop 64),
    smooth_top.eventually (eventually_ge_atTop (((b+7:ℕ):ℝ)+1))] with m hm hm0 hr hrb
  intro R Y E J bits G hG hE hJ hbits
  have hr1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 64) hr
  have hr0 : 0 < R := zero_lt_one.trans_le hr1
  have absorb (k : ℕ) (hk : k+1 ≤ b+a+200) : 64*((m:ℝ)*R^k) ≤ Y := by
    calc
      _ ≤ R*((m:ℝ)*R^k) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (m:ℝ)*R^(k+1) := by rw [pow_succ]; ring
      _ ≤ Y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hk) (by positivity)
  have hfac : Real.log (J.factorial:ℝ) ≤ (m:ℝ)*R^(b+7+2) := by
    have hf := J.factorial_pos
    have ht : (J.factorial:ℝ) ≤ ((m:ℝ)*R^(b+7))^J := by
      refine (Nat.cast_le.mpr (Nat.factorial_le_pow J)).trans ?_
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hJ _
    have he := Real.log_le_log (by positivity : (0:ℝ) < J.factorial) ht
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at he
    have hx : Real.log m + ((b+7:ℕ):ℝ)*Real.log R ≤ R^2 := by
      change Real.log m ≤ R at hm
      change _ ≤ R at hrb
      linarith only [hm,mul_le_mul_of_nonneg_right hrb hr0.le,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0) (Nat.cast_nonneg (b+7)),
        (Nat.cast_nonneg (α:=ℝ) (b+7))]
    rw [pow_add R (b+7) 2,← mul_assoc]
    exact he.trans ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg J)).trans
      (mul_le_mul_of_nonneg_right hJ (sq_nonneg _)))
  have hy : 0 ≤ Y := by unfold Y; positivity
  refine ⟨by linarith only [absorb (b+10) (by omega),hy],?_,by
    linarith only [hfac,absorb (b+7+2) (by omega),hy],?_⟩
  · have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hG,hbits,absorb (b+7) (by omega),mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg bits)]
  · intro Z hZ
    have hz := mul_le_mul_of_nonneg_left hZ (show 0 ≤ (E:ℝ)+J by positivity)
    have he := mul_le_mul_of_nonneg_right (add_le_add hE hJ) (show 0 ≤ R^a by positivity)
    have hb := absorb (b+7+a) (by omega)
    rw [pow_add R (b+7) a] at hb
    linarith only [hz,he,hb,hy]

#print axioms psiRawBudgetScale
end Q484.Signed.Direct
