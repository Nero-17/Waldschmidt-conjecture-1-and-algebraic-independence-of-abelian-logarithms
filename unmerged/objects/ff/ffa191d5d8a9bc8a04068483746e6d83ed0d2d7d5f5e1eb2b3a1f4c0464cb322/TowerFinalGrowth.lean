import Q484.Scales.Absorption
import Q484.Upper.TargetJetSize
import Q484.Smooth.Principal

namespace Q484.QuantTheta
open Q484.Scales Q484.Smooth Q484.Upper Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem towerFinalGrowth {m aux : ℕ → ℕ} (scale : PaperScale m aux) (w : ℝ) (count : ℕ) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let n := ⌈R^31⌉₊^2
    let A := (2*(count:ℝ)+2)*((n:ℝ)+count+1)
    ∀ x height Hbudget recvHeight aMax : ℝ,
    x ≤ (m j:ℝ)*R^w → height ≤ (m j:ℝ)*R^w → Hbudget ≤ (m j:ℝ)*R^w →
    recvHeight ≤ (m j:ℝ)*R^w → aMax ≤ (m j:ℝ)*R^w →
    ∀ u : ℝ, ((⌈w⌉₊+130:ℕ):ℝ) ≤ u →
    let B := ⌈(x + n * height) / Real.log 2⌉₊
    ((B:ℝ) + (Hbudget+recvHeight) + count*(n:ℝ)^2 + A) * Real.log 2 ≤
      (m j:ℝ)*R^u*Real.log 2 ∧
    max (B:ℝ) (recvHeight+count*(n:ℝ)^2) ≤ (m j:ℝ)*R^u ∧
    aMax + A ≤ (m j:ℝ)*R^u := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (count:ℝ)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (1/Real.log 2))]
    with j hm hr hc hl
  intro R n A x height Hbudget recvHeight aMax hx hh hb hv ha u hu B
  have hm' : 1 ≤ (m j:ℝ) := by exact_mod_cast hm
  change 8 ≤ R at hr
  change (count:ℝ) ≤ R at hc
  change 1/Real.log 2 ≤ R at hl
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := (m j:ℝ)*R^⌈w⌉₊
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hr1)
  have hD0 := zero_lt_one.trans_le hD
  have hbase : (m j:ℝ)*R^w ≤ D := by
    unfold D
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (Nat.le_ceil _))
      (Nat.cast_nonneg _)
  have hn : (n:ℝ) ≤ R^64 := by
    have hceil : (⌈R^31⌉₊:ℝ) ≤ R^32 := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ R^31)).le.trans ?_
      rw [pow_succ R 31]
      nlinarith [one_le_pow₀ hr1 (n:=31)]
    unfold n
    rw [Nat.cast_pow, show 64 = 32*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _
  have h64 : 1 ≤ R^64 := one_le_pow₀ hr1
  have hA : A ≤ R^67 := by
    have h₁ : 2*(count:ℝ)+2 ≤ R^2 := by nlinarith
    have h₂ : (n:ℝ)+count+1 ≤ R^65 := by
      have hR : R ≤ R^64 := le_self_pow₀ hr1 (by decide : 64 ≠ 0)
      rw [pow_succ R 64]
      nlinarith
    exact (mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)).trans_eq (by ring)
  have hB : (B:ℝ) ≤ 3*(D*R^65) := by
    have hab : x + n*height ≤ 2*(D*R^64) := by
      have hmul := mul_le_mul_of_nonneg_left (hh.trans hbase) (Nat.cast_nonneg (α:=ℝ) n)
      have hmul' := mul_le_mul_of_nonneg_right hn hD0.le
      nlinarith [hx.trans hbase]
    have hdiv : (x + n*height) / Real.log 2 ≤ 2*(D*R^65) := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul hab hl (by positivity) (by positivity)).trans_eq (by ring)
    have hceil := Nat.ceil_mono hdiv
    have hone : 1 ≤ D*R^65 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hr1)
    exact (Nat.cast_le.mpr hceil).trans
      ((Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(D*R^65))).le.trans (by linarith))
  let Z := D*R^129
  have hz : D ≤ Z := le_mul_of_one_le_right hD0.le (one_le_pow₀ hr1)
  have hz₀ := hD0.trans_le hz
  have h₁ : (B:ℝ) ≤ 3*Z := hB.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 65 ≤ 129)) hD0.le) (by norm_num))
  have hz' : R^129 ≤ Z := le_mul_of_one_le_left (by positivity) hD
  have h₂ : A ≤ Z := hA.trans ((pow_le_pow_right₀ hr1 (by decide : 67 ≤ 129)).trans hz')
  have h₃ : count*(n:ℝ)^2 ≤ Z := by
    refine le_trans ?_ hz'
    exact (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
      (sq_nonneg _) hr0.le).trans_eq (by ring)
  have h₄ : 8*Z ≤ (m j:ℝ)*R^u := by
    refine (mul_le_mul_of_nonneg_right hr hz₀.le).trans ?_
    calc
      R*Z = (m j:ℝ)*R^(⌈w⌉₊+130 : ℕ) := by unfold Z D; rw [pow_add]; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hu)
          (Nat.cast_nonneg _)
  have h₅ := hbase.trans hz
  refine ⟨mul_le_mul_of_nonneg_right ?_ hlog.le, max_le ?_ ?_, ?_⟩ <;>
    linarith only [h₁,h₂,h₃,h₄,hz₀,hb.trans h₅,hv.trans h₅,ha.trans h₅]

end Q484.QuantTheta
