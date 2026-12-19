import Q484.SignedFull.PhysicalMassTail
import Q484.Scales.CoordinateInitial

namespace Q484.HeightGrid
open Q484.Scales Filter Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem etaActualScale {seq D : ℕ → ℕ} (h : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) (baseDegree : ℝ) {e n : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) :
    ∀ᶠ i in atTop,
    let m := (seq i:ℝ)
    let u := (auxU k (seq i):ℝ)
    let rad := smoothR (seq i)
    let P₀ := m * (D i:ℝ)^e
    let gain := P₀ * rad^n
    let precision := P₀ * rad^(n+6)
    let br : ℝ := 1
    let cr : ℝ := 1
    let dr : ℝ := 5
    0 < gain ∧ 2 ≤ rad ∧ rad ^ (-cr) * baseDegree < 2 ∧
    br ≤ dr ∧
    3 * (gain * rad ^ dr) + 1 ≤ m^4 ∧
    2 * (gain * rad ^ dr) + 1 ≤ precision ∧
    gain * rad ^ (br + cr + 2) ≤ m^12 ∧
    -(gain * rad ^ br) + gain * rad ^ (br - 1) + u + 1 ≤ -(u^400) ∧
    -(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)
      + u + 1 ≤ -(u^400) := by
  have uSmall := ((h.U_R k ((400:ℕ):ℝ) zero_lt_one).trans
    (h.R_D 1 zero_lt_one)).trans (h.D_m 1 zero_lt_one)
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 2),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop baseDegree),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1),
    uSmall.def zero_lt_one, (h.R_D (n+6) zero_lt_one).def zero_lt_one,
    (h.D_m (e+1) zero_lt_one).def zero_lt_one] with i hm hd hr hb hu hus hrs hds
  intro m u rad P₀ gain precision br cr dr
  have hm' : 2 ≤ m := by unfold m; exact_mod_cast hm
  have hd' : 1 ≤ (D i:ℝ) := by exact_mod_cast hd
  have hd₀ : 0 < (D i:ℝ) := by linarith only [hd']
  have hr' : 8 ≤ rad := hr
  have hu' : 1 ≤ u := by unfold u; exact_mod_cast (show 1 ≤ auxU k (seq i) from hu)
  have hr₁ : 1 ≤ rad := by linarith only [hr']
  have hm₁ : 1 ≤ m := by linarith only [hm']
  have hr₀ : 0 < rad := by linarith only [hr']
  have hm₀ : 0 < m := by linarith only [hm']
  rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Nat.abs_cast] at hus
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) _), Nat.abs_cast] at hrs
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Nat.abs_cast] at hds
  have hg : m ≤ gain := (le_mul_of_one_le_right hm₀.le (Real.one_le_rpow hd' he)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr₁ hn))
  have hg₁ : 1 ≤ gain := hm₁.trans hg
  have hg₀ : 0 < gain := hm₀.trans_le hg
  have hpu : precision ≤ m^2 := by
    calc
      _ ≤ m * (D i:ℝ)^e * (D i:ℝ) := mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = m * (D i:ℝ)^(e+1) := by rw [Real.rpow_add_one (by positivity : (D i:ℝ) ≠ 0),mul_assoc]
      _ ≤ m^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hds hm₀.le
  have hp : precision = gain * rad^5 * rad := by
    unfold precision gain
    rw [Real.rpow_add hr₀, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h₄ : gain ≤ gain * rad^4 := le_mul_of_one_le_right hg₀.le (one_le_pow₀ hr₁)
  have h₅ : 8 * (gain * rad^4) ≤ gain * rad^5 := by
    rw [pow_succ rad 4, ← mul_assoc gain, mul_comm 8]
    exact mul_le_mul_of_nonneg_left hr' (by positivity)
  have h₆ : 8 * (gain * rad^5) ≤ precision := by
    rw [hp,mul_comm 8]
    exact mul_le_mul_of_nonneg_left hr' (by positivity)
  have hu₄ : u^400 ≤ gain := le_trans hus hg
  have hu₁ : u ≤ u^400 := by simpa using pow_le_pow_right₀ hu' (show 1 ≤ 400 by decide)
  have hbase : rad ^ (-cr) * baseDegree < 2 := by
    rw [show cr = 1 from rfl,Real.rpow_neg_one,inv_mul_lt_iff₀ hr₀]
    linarith only [hr',show baseDegree ≤ rad from hb]
  refine ⟨hg₀,by linarith only [hr'],hbase,by norm_num [br,dr],?_⟩
  have r₄ : rad ^ (br + cr + 2) = rad^4 := by
    rw [show br + cr + 2 = ((4:ℕ):ℝ) by norm_num [br,cr],Real.rpow_natCast]
  have r₅ : rad ^ dr = rad^5 := by
    rw [show dr = ((5:ℕ):ℝ) by norm_num [dr],Real.rpow_natCast]
  rw [r₄,r₅,show br = 1 from rfl,Real.rpow_one,sub_self,Real.rpow_zero,mul_one,mul_one]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hg₁,h₄,h₅,h₆,hpu,pow_le_pow_right₀ hm₁ (show 2 ≤ 4 by decide)]
  · linarith only [hg₁,h₄,h₅,h₆]
  · linarith only [hg₁,h₄,h₅,h₆,hpu,pow_le_pow_right₀ hm₁ (show 2 ≤ 12 by decide)]
  · linarith only [hg₁,hu₄,hu₁,mul_le_mul_of_nonneg_left hr' hg₀.le]
  · linarith only [hg₁,hu₄,hu₁,h₄,h₅]

theorem etaActualCharge {seq D : ℕ → ℕ} (h : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
    let u := auxU k (seq i)
    let rad := smoothR (seq i)
    ∀ {P₀ n charge A j : ℝ}, 1 ≤ P₀ → 0 ≤ n →
    charge ≤ P₀ * rad^n → A ≤ P₀ * rad^n → j ≤ P₀ * rad^n →
    let gain := P₀ * rad^(n+1)
    let br : ℝ := 1
    charge ≤ gain * rad ^ (br - 1) ∧
    3 * (((u^100:ℕ):ℝ) * ((u:ℝ)+A)) ≤ 2 * (gain * rad ^ (br - 1)) ∧
    j ≤ 2 * (gain * rad ^ (br - 1)) := by
  filter_upwards [h.coordinate_charge_scale k,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hs hu hr
  intro u rad P₀ n charge A j hp hn hc ha hj gain br
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u from hu)
  have hr' : 1 ≤ rad := hr
  have hr₀ : 0 < rad := zero_lt_one.trans_le hr'
  have hb : 1 ≤ P₀ * rad^n := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr' hn)
  have hg : gain = P₀ * rad^n * rad := by unfold gain; rw [Real.rpow_add_one hr₀.ne',mul_assoc]
  have hbg : P₀ * rad^n ≤ gain := by rw [hg]; exact le_mul_of_one_le_right (by linarith only [hb]) hr'
  rw [show br = 1 from rfl,sub_self,Real.rpow_zero,mul_one,Nat.cast_pow]
  refine ⟨hc.trans hbg,?_,by linarith only [hb,hbg,hj]⟩
  have hx : (u:ℝ)^100 * u ≤ (u:ℝ)^501 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hu' (by decide)
  have hy : (u:ℝ)^100 ≤ (u:ℝ)^501 := pow_le_pow_right₀ hu' (by decide)
  have hz := mul_le_mul_of_nonneg_left (show 16*(u:ℝ)^501 ≤ rad from hs)
    (show 0 ≤ P₀ * rad^n by linarith only [hb])
  rw [hg]
  linarith only [hz,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (u:ℝ)^100),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ P₀ * rad^n by linarith only [hb]),
    le_mul_of_one_le_left (by positivity : 0 ≤ (u:ℝ)^501) hb,hx,show 0 ≤ (u:ℝ)^501 by positivity]

end Q484.HeightGrid
