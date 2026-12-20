import Q484.SignedFull.DirectPsiRowCount
import Q484.Scales.LogScale

namespace Q484.Signed.Direct
open Q484.Scales Filter
set_option maxHeartbeats 1200000

private theorem psiRow_log : ∀ᶠ x : ℕ in atTop, Real.log x ≤ smoothR x := by
  have ht : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with x hx
  change 2 ≤ Real.log x at hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx' : Real.log x ≤ X x := by
    unfold X Real.logb
    rw [le_div_iff₀ h2]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hX : 2 ≤ X x := hx.trans hx'
  have hb : 1 ≤ Real.logb 2 (X x) := by
    rw [Real.logb,le_div_iff₀ h2,one_mul]
    exact Real.log_le_log (by norm_num) hX
  refine hx'.trans ?_
  calc
    X x = (2:ℝ) ^ Real.logb 2 (X x) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    _ ≤ smoothR x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

private theorem psiRow_large (P R : ℝ) (a : ℕ) (hp : 1 ≤ P) (hr : 100 ≤ R) :
    20 * (P * (R^a * R^2)) ≤ P * R^(a+8) * Real.log 2 := by
  have h : 40 ≤ R^6 := by
    exact le_trans (by norm_num : (40:ℝ) ≤ 100^6)
      (pow_le_pow_left₀ (by norm_num) hr _)
  have h' : 20 ≤ R^6 * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  have he := mul_le_mul_of_nonneg_left h' (show 0 ≤ P * (R^a * R^2) by positivity)
  rw [show a+8 = a+2+6 by omega,pow_add,pow_add]
  linarith only [he]

theorem psiRowCount_scale (m r d a : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (P : ℝ) (cut J D₀ : ℕ) (H₀ M G L : ℝ),
    (x:ℝ) ≤ P → P ≤ (x:ℝ)^2 → (cut:ℝ) ≤ P → (J:ℝ) ≤ P → (D₀:ℝ) ≤ P →
    H₀ ≤ P → 0 ≤ M → M ≤ smoothR x ^ a → 0 ≤ G → G ≤ smoothR x ^ a →
    1 ≤ L → Real.log L ≤ smoothR x ^ a →
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^r) +
      J * (G + Real.log ((((r:ℝ)+1)*((2:ℝ)+1)^r) * (((D₀+J*2:ℕ):ℝ)+1)))
    psiRowCount m r cut d J D₀ growth M L ≤ P * smoothR x ^ (a+8) * Real.log 2 := by
  filter_upwards [psiRow_log,eventually_ge_atTop 1,smooth_top.eventually (eventually_ge_atTop 100),
    smooth_top.eventually (eventually_ge_atTop ((m:ℝ)+1)),
    smooth_top.eventually (eventually_ge_atTop (r:ℝ)),
    smooth_top.eventually (eventually_ge_atTop (Real.log (max 1 ((d:ℝ)*d)))),
    smooth_top.eventually (eventually_ge_atTop (Real.log (((r:ℝ)+1)*((2:ℝ)+1)^r)))]
    with x hx hx1 hr hm hr' hd hc
  intro P cut J D₀ H₀ M G L hp hp' hcut hj hD hH hM hM' hG₀ hG hL hL' growth
  let R := smoothR x
  have hx2 : (1:ℝ) ≤ x := by exact_mod_cast hx1
  have hp1 := hx2.trans hp
  have hr1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 100) hr
  have hlog (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3*P) :
      Real.log (t+1) ≤ 3*R := by
    refine (Real.log_le_log (by positivity) (show t+1 ≤ 4*(x:ℝ)^2 by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    dsimp [R]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  let B := R^a * R^2
  have hb : R^2 ≤ B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1)
  have ha : R^a ≤ B := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1)
  have hrb : R ≤ B := le_trans (by nlinarith : R ≤ R^2) hb
  have hpb : B ≤ P*B := le_mul_of_one_le_left (by positivity) hp1
  have hpB : P ≤ P*B := le_mul_of_one_le_right (by positivity) (hr1.trans hrb)
  have hpow (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3*P) (k : ℕ) (hk : (k:ℝ) ≤ R) :
      Real.log ((t+1)^k) ≤ 3*(P*B) := by
    rw [Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (hlog t ht ht') (Nat.cast_nonneg k)
    nlinarith only [hh, mul_le_mul_of_nonneg_right hk (show 0 ≤ R by positivity),hb,hpb]
  have ht : ((D₀+J*2:ℕ):ℝ) ≤ 3*P := by push_cast; linarith
  have hc₁ := hpow cut (by positivity) (by linarith) (m+1) (by push_cast; exact hm)
  have hc₂ := hpow D₀ (by positivity) (by linarith) r hr'
  have hc₃ := hpow ((D₀+J*2:ℕ):ℝ) (by positivity) ht r hr'
  have hg : growth ≤ 9*(P*B) := by
    dsimp [growth]
    rw [Real.log_mul (by positivity) (by positivity)]
    have ht' := hlog ((D₀+J*2:ℕ):ℝ) (by positivity) ht
    have hu : G + (Real.log (((r:ℝ)+1)*((2:ℝ)+1)^r) + Real.log (((D₀+J*2:ℕ):ℝ)+1)) ≤ 5*B := by
      change G ≤ R^a at hG
      change _ ≤ R at hc
      linarith only [hG,ha,hc,ht',hrb]
    linarith only [hH,hpB,hc₂,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg J),mul_le_mul_of_nonneg_right hj (show 0 ≤ B by positivity)]
  have hg' : max 0 growth ≤ 9*(P*B) := max_le (by positivity) hg
  have hd' := mul_le_mul hj (hd.trans hrb) (Real.log_nonneg (le_max_left _ _)) (by positivity)
  have hM₁ := mul_le_mul (hM'.trans ha) ht (by positivity) (by positivity)
  have hL₁ := mul_le_mul hcut (hL'.trans ha) (Real.log_nonneg hL) (by positivity)
  refine le_trans ?_ (psiRow_large P R a hp1 hr)
  unfold psiRowCount
  change _ ≤ 20 * (P*B)
  linarith only [hc₁,hd',hg',hM₁,hc₃,hL₁]

#print axioms psiRowCount_scale
end Q484.Signed.Direct
