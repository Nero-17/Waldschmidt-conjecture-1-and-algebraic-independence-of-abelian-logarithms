import Q484.Scales.LogScale

namespace Q484.Signed.Direct
open Q484.Scales Filter

theorem psiRowPriceScale (a : ℕ) : ∀ᶠ x : ℕ in atTop,
    ∀ (P : ℝ) (cut J D₀ : ℕ) (Q₀ X₂ M G Z₁ : ℝ),
    (x:ℝ) ≤ P → P ≤ (x:ℝ)^2 → (cut:ℝ) ≤ P → (J:ℝ) ≤ P → (D₀:ℝ) ≤ P →
    Q₀ ≤ P → X₂ ≤ smoothR x^a → M ≤ smoothR x^a → G ≤ smoothR x^a → Z₁ ≤ smoothR x^a →
    Q₀ + D₀*(X₂+M) + J*(G + 2*(X₂+M)) + Real.log (J.factorial:ℝ) + cut*Z₁ ≤
      (P*smoothR x^(a+8))*Real.log 2 := by
  filter_upwards [eventually_ge_atTop 4,smooth_top.eventually (eventually_ge_atTop 2)] with x hx hr
  intro P cut J D₀ Q₀ X₂ M G Z₁ hP hP' hc hj hd hQ hX hM hG hZ
  have hx4 : (4:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hp0 := (Nat.cast_nonneg x).trans hP
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl2 : 1/2 ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have hx2 : 2 ≤ X x := by
    unfold X Real.logb
    rw [le_div_iff₀ hl]
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith : (2:ℝ)^2 ≤ x)
    rw [Real.log_pow] at ht
    norm_num at ht
    exact ht
  have hxR : X x ≤ smoothR x := by
    have hlog : 1 ≤ Real.logb 2 (X x) := by
      rw [Real.logb,le_div_iff₀ hl,one_mul]
      exact Real.log_le_log (by norm_num) hx2
    exact (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
      (by linarith : 0 < X x)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  have hlogx : Real.log x ≤ smoothR x := by
    unfold X Real.logb at hxR
    exact ((div_le_iff₀ hl).mp hxR).trans (mul_le_of_le_one_right (smoothR_pos x).le hl1)
  have hf : Real.log (J.factorial:ℝ) ≤ P*(2*smoothR x) := by
    have hf0 := J.factorial_pos
    have ht : (J.factorial:ℝ) ≤ ((x:ℝ)^2)^J := by
      refine (Nat.cast_le.mpr (Nat.factorial_le_pow J)).trans ?_
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hj.trans hP') _
    have he := Real.log_le_log (by positivity : (0:ℝ) < J.factorial) ht
    rw [Real.log_pow,Real.log_pow] at he
    norm_num at he
    exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogx (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg J)).trans (mul_le_mul_of_nonneg_right hj (by linarith)))
  let R := smoothR x
  have hr1 : 1 ≤ R := by unfold R; linarith
  have hr0 := zero_le_one.trans hr1
  have ha := one_le_pow₀ (n:=a) hr1
  have hd' : D₀*(X₂+M) ≤ P*(R^a+R^a) :=
    (mul_le_mul_of_nonneg_left (add_le_add hX hM) (Nat.cast_nonneg D₀)).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
  have hj' : J*(G+2*(X₂+M)) ≤ P*(R^a+2*(R^a+R^a)) :=
    (mul_le_mul_of_nonneg_left (add_le_add hG (mul_le_mul_of_nonneg_left (add_le_add hX hM)
      (by norm_num : (0:ℝ) ≤ 2))) (Nat.cast_nonneg J)).trans
      (mul_le_mul_of_nonneg_right hj (by positivity))
  have hc' := (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg cut)).trans
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ R^a by positivity))
  refine (add_le_add (add_le_add (add_le_add (add_le_add hQ hd') hj') hf) hc').trans ?_
  change P + P*(R^a+R^a) + P*(R^a+2*(R^a+R^a)) + P*(2*R) + P*R^a ≤ P*R^(a+8)*Real.log 2
  have h7 : 22 ≤ R^7 := (by norm_num : (22:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) hr 7)
  have h8 : 11*R ≤ R^8 * Real.log 2 := by
    rw [show R^8 = R^7*R by ring]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul h7 hl2 (by norm_num) (by positivity)) hr0]
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left h8 (show 0 ≤ P*R^a by positivity),
    mul_le_mul_of_nonneg_left hr1 (show 0 ≤ P*R^a by positivity),
    mul_le_mul_of_nonneg_left ha hp0,mul_le_mul_of_nonneg_left ha (show 0 ≤ P*R by positivity)]

#print axioms psiRowPriceScale
end Q484.Signed.Direct
