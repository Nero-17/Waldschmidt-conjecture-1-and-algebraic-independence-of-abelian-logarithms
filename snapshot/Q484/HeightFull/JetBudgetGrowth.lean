import Q484.HeightFull.JetWordGrowth

namespace Q484.HeightFull
open Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 3500000

theorem jetBudgetGrowth (I : Type) [Fintype I] (l b w p : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J := jetOrder m
    ∀ (d : ℕ) (H B₀ B₁ B A : ℝ), (d:ℝ) ≤ (m:ℝ) * R^w → 0 ≤ H → H ≤ (m:ℝ) * R^w →
    0 ≤ B₀ → B₀ ≤ R^w → 0 ≤ B₁ → B₁ ≤ R^w → 0 ≤ B → B ≤ R^w → 0 ≤ A → A ≤ R^w →
    let D := d+J*b
    let M := zeroWordHeight I l J d b H G
    let C := Real.log (((D:ℝ)+1)^Fintype.card I)
    let recv := (H + d*B₁ + J*(G + b*B₁ + Real.log p)) / Real.log 2
    let row := M+B₀*D+C
    let budget := (M+(B+A)*D+C)/Real.log 2
    let arch := (max 0 M + A*D+C)/Real.log 2
    let bound := (m:ℝ)*R^(w+w+50)
    0 ≤ row ∧ row ≤ bound ∧ budget ≤ bound ∧ recv ≤ bound ∧ 0 ≤ arch ∧ arch ≤ bound := by
  filter_upwards [jetWordGrowth I l b w hG, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 20),
    smooth_top.eventually (eventually_ge_atTop G),
    smooth_top.eventually (eventually_ge_atTop (Real.log p)),
    smooth_top.eventually (eventually_ge_atTop (1 / Real.log 2))]
    with m hw hm hr hg hp hlog
  intro R J d H B₀ B₁ B A hd hh hh' hb₀ hb₀' hb₁ hb₁' hb hb' ha ha' D M C recv row budget arch bound
  let X := (m:ℝ)*R^(w+44)
  let Y := X*R^(w+2)
  have hR : 20 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith only [hR]
  have hR0 := zero_lt_one.trans_le hr1
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  obtain ⟨hM,hC,hMC,hD,hJ⟩ := hw d H hd hh hh'
  change 0 ≤ M at hM
  change 0 ≤ C at hC
  change M+H+C ≤ 11*(X*R^2) at hMC
  change (D:ℝ) ≤ X at hD
  change (J:ℝ) ≤ X at hJ
  have hpow (i : ℕ) (hi : i ≤ w+2) : X*R^i ≤ Y :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hi) hx
  have hmain : M+H+C ≤ 11*Y := hMC.trans
    (mul_le_mul_of_nonneg_left (hpow 2 (by omega)) (by norm_num))
  have hprod (x : ℝ) (h : x ≤ R^w) : x*D ≤ Y := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D) |>.trans (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ R^w))).trans
      (hpow w (by omega))
  have hrecv : H + d*B₁ + J*(G + b*B₁ + Real.log p) ≤ 14*Y := by
    have h₁ : (J:ℝ)*G ≤ Y := (mul_le_mul hJ (show G ≤ R from hg) hG hx).trans
      (by simpa only [pow_one] using hpow 1 (by omega))
    have h₂ : (J:ℝ)*Real.log p ≤ Y := by
      exact (mul_le_mul_of_nonneg_left (show Real.log p ≤ R from hp) (Nat.cast_nonneg J)).trans
        ((mul_le_mul_of_nonneg_right hJ hR0.le).trans
          (by simpa only [pow_one] using hpow 1 (by omega)))
    have h₃ := hprod B₁ hb₁'
    unfold D at h₃
    push_cast at h₃
    linarith only [hmain,hM,hC,h₁,h₂,h₃]
  have hscale : 14*Y*R ≤ bound := by
    have he : Y*R*R^3 = bound := by
      unfold Y X bound
      rw [mul_assoc (m:ℝ), ← pow_add, mul_assoc (m:ℝ), ← pow_succ,
        mul_assoc (m:ℝ), ← pow_add, show w+44+(w+2)+1+3 = w+w+50 by omega]
    rw [← he, mul_assoc, mul_comm (14:ℝ)]
    exact mul_le_mul_of_nonneg_left (show 14 ≤ R^3 from
      (by linarith only [hR] : (14:ℝ) ≤ R).trans (le_self_pow₀ hr1 (by decide))) (by positivity)
  have hbits {z : ℝ} (hz : z ≤ 14*Y) : z / Real.log 2 ≤ bound := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul hz (show 1 / Real.log 2 ≤ R from hlog)
      (by positivity) (by positivity)).trans hscale
  have hBA := hprod B hb'
  have hAA := hprod A ha'
  rw [show arch = (M+A*D+C)/Real.log 2 by unfold arch; rw [max_eq_right hM]]
  refine ⟨by unfold row; positivity,?_,?_,hbits hrecv,by positivity,?_⟩
  · unfold row
    exact (show M+B₀*D+C ≤ 14*Y by linarith only [hmain,hh,hprod B₀ hb₀',hy]).trans
      ((le_mul_of_one_le_right (by positivity) hr1).trans hscale)
  · apply hbits
    linarith only [hmain,hh,hBA,hAA,hy]
  · apply hbits
    linarith only [hmain,hh,hAA,hy]

#print axioms jetBudgetGrowth
end Q484.HeightFull
