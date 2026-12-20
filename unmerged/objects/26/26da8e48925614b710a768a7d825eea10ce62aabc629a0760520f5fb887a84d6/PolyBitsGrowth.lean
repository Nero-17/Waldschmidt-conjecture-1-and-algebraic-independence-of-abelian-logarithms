import Q484.QuantFull.PolyDiscGrowth
namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Q484.Smooth Q484.Local Filter
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem polyBitsBound {x Y : ℝ} (hx : 0 < x) (hy : 0 ≤ Y) (h : Real.log x ≤ Y) :
    polyGridBits x ≤ 2*Y := by
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    linarith
  unfold polyGridBits
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
  have h₁ : Real.log (max 1 x) ≤ Y := by
    rcases le_total 1 x with h'|h'
    · rwa [max_eq_right h']
    · simpa [max_eq_left h'] using hy
  nlinarith

theorem polyFactBound {X S : ℝ} (hx : 1 ≤ X) (hl : Real.log X ≤ S^2)
    {k : ℕ} (hk : (k:ℝ) ≤ X) : Real.log (k.factorial:ℝ) ≤ X*S^2 := by
  have h : (k.factorial:ℝ) ≤ X^k :=
    (show (k.factorial:ℝ) ≤ (k:ℝ)^k by exact_mod_cast Nat.factorial_le_pow k).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk k)
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  exact h'.trans (mul_le_mul hk hl (Real.log_nonneg hx) (zero_le_one.trans hx))

theorem polyLocalGrowth (p cut J r bits : ℕ) (X S G δ : ℝ)
    (hx : 1 ≤ X) (hs : 1 ≤ S) (hp : 0 < p) (hpl : Real.log (p:ℝ) ≤ S)
    (hg : 1 ≤ G) (hgl : Real.log G ≤ S) (hd : 0 < δ) (hdl : -Real.log δ ≤ S)
    (hb : (bits:ℝ) ≤ X) (hr : (r:ℝ) ≤ X) (hk : ((cut+J+J:ℕ):ℝ) ≤ X) :
    let Braw := polyGridBits ((2:ℝ)^bits * G ^ r / δ ^ (cut+J))
    let BP := polyGridBits ((2:ℝ)^Braw * (p:ℝ)^J)
    let BQ := polyGridBits ((p:ℝ)^(cut+J+J))
    BP+BQ ≤ 16*(X*S^2) := by
  intro Braw BP BQ
  have hS : S ≤ S^2 := by nlinarith
  have hX : X ≤ X*S^2 := le_mul_of_one_le_right (by positivity) (hs.trans hS)
  have prod {k : ℕ} {y : ℝ} (h : (k:ℝ) ≤ X) (hy : y ≤ S) :
      (k:ℝ)*y ≤ X*S^2 := (mul_le_mul_of_nonneg_left (hy.trans hS) (Nat.cast_nonneg k)).trans
        (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have hc : ((cut+J:ℕ):ℝ) ≤ X := by push_cast at hk ⊢; linarith
  have hj : (J:ℝ) ≤ X := by push_cast at hk; linarith
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : Braw ≤ 2*(3*(X*S^2)) := by
    apply polyBitsBound (by positivity) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    linarith only [prod hb (hl.trans hs),prod hr hgl,prod hc hdl]
  have h₂ : BP ≤ 2*(7*(X*S^2)) := by
    apply polyBitsBound (by positivity) (by positivity)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num),Real.log_pow]
    have h₀ : 0 ≤ Braw := polyGridBits_nonneg _
    linarith only [h₁,mul_le_mul_of_nonneg_left hl h₀,prod hj hpl]
  have h₃ : BQ ≤ 2*(X*S^2) := by
    apply polyBitsBound (by positivity) (by positivity)
    rw [Real.log_pow]
    exact prod hk hpl
  linarith only [h₂,h₃]

end Q484.QuantTheta
