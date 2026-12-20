import Q484.FourierCut.JetScale
import Q484.Upper.TargetJetSize
import Q484.Smooth.GlobalBoxesCard
import Q484.Readout.GridComplete
import Q484.Scales.Absorption

namespace Q484.QuantTheta
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.Upper
open scoped Classical
set_option maxHeartbeats 2500000

private theorem sourcePow (m a : ℕ) :
    (m:ℝ)^a ≤ (2:ℝ)^((m:ℝ)*(a:ℝ)) := by
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) _

private theorem sourceGrowth {R P : ℝ} (hr : 2 ≤ R) (hp : 1 ≤ P)
    (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (ha : a + 2 ≤ R) (ha' : 0 ≤ a) :
    P * a + 1 + P * R ^ x ≤ P * R ^ (x + 1) := by
  have hR : 1 ≤ R := by linarith
  have h₁ : P ≤ P * R ^ x := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hR hx)
  have h₂ := mul_le_mul_of_nonneg_right h₁ ha'
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ P * R ^ x by linarith)
  rw [Real.rpow_add (by linarith : 0 < R), Real.rpow_one, ← mul_assoc]
  linarith

theorem sourceGridBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (U : Type) [Fintype U] [DecidableEq U] (d power k d₀ : ℕ) {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^power
      let R := smoothR m
      let l := d
      let Jmax := m * ⌈R⌉₊^(k+65)
      let P := precision α m (deg j)
      let H := ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N], ∀ J ≤ Jmax,
      (Fintype.card (JetIndex l J × Multiplicative (FullGrid U N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T) ∧
      (2*(m:ℝ)^2 + 1)^l * 2^H ≤ (2:ℝ)^(P*R^((d₀+8:ℕ):ℝ)) := by

  let a := 2*d + power*Fintype.card (Letter U)
  filter_upwards [scale.m_top.eventually (targetJetSize19 k d),
    scale.m_top.eventually (eventually_ge_atTop 3), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((a:ℝ) + (3*d:ℕ) + 2))]
    with j hj hm hd hr
  intro m N R l Jmax P H s bits nz J hJ
  have hm₃ : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m from hm)
  have hd₁ : 1 ≤ (deg j:ℝ) := by exact_mod_cast hd
  have hmp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd₁ (by positivity : 0 ≤ 2*α))
  have hp : 1 ≤ P := by linarith
  have hr₀ : (a:ℝ) + ((3*l:ℕ):ℝ) + 2 ≤ R := hr
  have hr₂ : 2 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) a, Nat.cast_nonneg (α:=ℝ) (3*l)]
  have hr₁ : 1 ≤ R := by linarith
  constructor
  · have hcard : Fintype.card (JetIndex l J × Multiplicative (FullGrid U N)) ≤ m^a := by
      rw [Fintype.card_prod, Fintype.card_congr (Multiplicative.toAdd :
        Multiplicative (FullGrid U N) ≃ _), Fintype.card_congr (fullGridEquiv U N),
        Fintype.card_fun, Fintype.card_fin]
      change _ ≤ m^(2*l + power*Fintype.card (Letter U))
      rw [pow_add, pow_mul, pow_mul m power]
      exact Nat.mul_le_mul_right _ ((jetIndex_card_le_pow l J).trans (Nat.pow_le_pow_left (hJ.trans hj.1) l))
    have hcost := sourceGrowth hr₂ hp T hT (a:ℝ)
      (by linarith [Nat.cast_nonneg (α:=ℝ) (3*l)]) (Nat.cast_nonneg _)
    have hb : P*R^(T+1) ≤ (bits:ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁
        (show T+1 ≤ s+T+(k:ℝ)+70 by
          unfold s
          linarith [Nat.cast_nonneg (α:=ℝ) (d₀+6), Nat.cast_nonneg (α:=ℝ) k]))
        (by linarith : 0 ≤ P)).trans (Nat.le_ceil _)
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans
      ((Nat.cast_pow m a).le.trans (sourcePow m a))) (by positivity : 0 ≤ (1/2:ℝ)^bits)).trans ?_
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hcost,hb,mul_le_mul_of_nonneg_right hmp (Nat.cast_nonneg (α:=ℝ) a)]
  · have hbase : 2*(m:ℝ)^2 + 1 ≤ (m:ℝ)^3 := by
      nlinarith [sq_nonneg ((m:ℝ)-1), mul_le_mul_of_nonneg_right hm₃ (sq_nonneg (m:ℝ))]
    have hcost := sourceGrowth hr₂ hp ((d₀+6:ℕ):ℝ) (Nat.cast_nonneg _) ((3*l:ℕ):ℝ)
      (by linarith [Nat.cast_nonneg (α:=ℝ) a]) (Nat.cast_nonneg _)
    have hH : (H:ℝ) ≤ P * R ^ ((d₀+6:ℕ):ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ P)
        (Real.rpow_nonneg (by linarith : 0 ≤ R) _))).le
    have hpow := pow_le_pow_left₀ (by positivity) hbase l
    rw [← pow_mul] at hpow
    refine (mul_le_mul_of_nonneg_right (hpow.trans (sourcePow m (3*l)))
      (by positivity : 0 ≤ (2:ℝ)^H)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁
      (show ((d₀+6:ℕ):ℝ)+1 ≤ ((d₀+8:ℕ):ℝ) by push_cast; linarith)) (by linarith : 0 ≤ P))
    linarith only [hcost,hH,mul_le_mul_of_nonneg_right hmp (Nat.cast_nonneg (α:=ℝ) (3*l))]

open Q484.FourierCut

theorem sourceRetainedBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (U : Type) [Fintype U] [DecidableEq U] (d : ℕ) {power : ℕ} (hp : 2 ≤ power)
    (k d₀ b : ℕ) {α T C : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T)
    (hC : ((d₀+2+8:ℕ):ℝ) ≤ C) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^power
      let R := smoothR m
      let P := precision α m (deg j)
      let H := ⌈P * R ^ ((d₀+2+6:ℕ):ℝ)⌉₊
      let s := ((d₀+2+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      let ℓ := ⌈P * R ^ (s + T + (k:ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < ℓ ∧ 0 < ⌊R⌋₊ ∧ ℓ * ⌊R⌋₊ ^ 40 ≤ N ∧ ℓ ≤ m^2 ∧
      ∀ [NeZero N], ∀ J ≤ m * ⌈R⌉₊^(k+65),
      (Fintype.card (JetIndex d J × Multiplicative (FullGrid U N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*R^T)) ∧
      (2*(m:ℝ)^2 + 1)^d * 2^H ≤ (2:ℝ)^(P*R^C) := by
  filter_upwards [sourceGridBudget scale U d power k (d₀+2) hα hT,
    jet_chart_scale scale hα (show 0 ≤ ((d₀+2+6:ℕ):ℝ) + 1 by positivity)
      hT (show 0 ≤ (b:ℝ)+1 by positivity) hp d 0 k,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j h hjet hr
  intro m N R P H s bits ℓ
  have hP : 0 ≤ P := by unfold P precision; positivity
  have hR : 1 ≤ R := hr
  obtain ⟨hl, hf, hn, hm, _⟩ := hjet 0 0 1 _ _
    (by rw [Nat.cast_zero]; exact mul_nonneg hP (Real.rpow_nonneg (zero_le_one.trans hR) _))
    (Nat.zero_le _) le_rfl (by simp) le_rfl le_rfl
  refine ⟨hl, hf, hn, hm, ?_⟩
  intro nz J hJ
  obtain ⟨he,hw⟩ := @h nz J hJ
  rw [neg_mul] at he
  exact ⟨he, hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hC) hP))⟩

#print axioms sourceRetainedBudget
end Q484.QuantTheta

