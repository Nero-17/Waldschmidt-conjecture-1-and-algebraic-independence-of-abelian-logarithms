import Q484.JointCrystal.Entry75JinSize
import Q484.PositiveSection.LetterAbsorb

namespace Q484.PositiveSection
open Filter Q484.Scales

private theorem jin_base_log {P s u : ℝ} (r : ℕ) (hp : 1 ≤ P)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hs' : s ≤ P) (hu' : u ≤ P) :
    Real.log (1 + s*u*(1+P)^r) ≤ ((r:ℝ)+3) * Real.log (2*P) := by
  have h₀ : 0 < P := by linarith
  have h₂ : 1 ≤ 2*P := by linarith
  have h : 1 + s*u*(1+P)^r ≤ (2*P)^(r+3) := by
    have h₁ : s*u*(1+P)^r ≤ (2*P)^(r+2) := by
      rw [pow_add (2*P) r 2, mul_comm ((2*P)^r), sq]
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hu (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    rw [pow_succ (2*P) (r+2)]
    have hx : 1 ≤ (2*P)^(r+2) := one_le_pow₀ h₂
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (2*P)^(r+2) by positivity)]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at he
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem jinMaskBudget (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J₀ := m * ⌈R⌉₊^(k+65)
    ∀ s u f r : ℕ, s ≤ ⌈R⌉₊^(k+3) → u ≤ ⌈R⌉₊^(k+3) →
      f ≤ ⌈R⌉₊ → r ≤ ⌈R⌉₊^2 →
      (1+(s:ℝ)*u*(1+J₀:ℝ)^r)^(jetOrder m+f*(m-1)) ≤ (2:ℝ)^((m:ℝ)*R^44) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [letterLogSmooth, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop ((2:ℝ)^(k+65))),
    smooth_top.eventually (eventually_ge_atTop (21*((k:ℝ)+68)/Real.log 2))]
    with m hl hm hr hp hc
  intro R J₀ s u f r hs hu hf hq
  change 1 ≤ R at hr
  change Real.log (m : ℝ) ≤ R at hl
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := zero_lt_one.trans_le hm'
  have hr₀ : 0 < R := zero_lt_one.trans_le hr
  have he : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hr₀.le]
  have hceil : 1 ≤ ⌈R⌉₊ := Nat.one_le_ceil_iff.mpr hr₀
  have hpow : (⌈R⌉₊ : ℝ)^(k+65) ≤ R^(k+66) := by
    refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
    rw [mul_pow, pow_succ' R (k+65)]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hJ : (J₀ : ℝ) ≤ (m:ℝ)*R^(k+66) := by
    unfold J₀
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hpow hm₀.le
  have hJ₁ : (1:ℝ) ≤ J₀ := by
    exact_mod_cast (show 1 ≤ J₀ from Nat.mul_pos hm (pow_pos hceil _))
  have hsub : ⌈R⌉₊^(k+3) ≤ J₀ :=
    (Nat.pow_le_pow_right hceil (show k+3 ≤ k+65 by omega)).trans
      (Nat.le_mul_of_pos_left _ hm)
  have hlog : Real.log (2*(J₀:ℝ)) ≤ ((k:ℝ)+68)*R := by
    have hj := Real.log_le_log (show 0 < 2*(J₀:ℝ) by linarith)
      (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.log_mul (by norm_num) (show (m:ℝ)*R^(k+66) ≠ 0 by positivity),
      Real.log_mul hm₀.ne' (by positivity),
      Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hj
    linarith only [hj,hl,hr,Nat.cast_nonneg (α := ℝ) k,Real.log_le_sub_one_of_pos hr₀,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr₀) (Nat.cast_nonneg (α := ℝ) k)]
  have hq' : (r:ℝ)+3 ≤ 7*R^2 := by
    have hq₀ : (r:ℝ) ≤ (⌈R⌉₊:ℝ)^2 := by exact_mod_cast hq
    linarith only [hq₀.trans (pow_le_pow_left₀ (by positivity) he 2),
      (show 1 ≤ R^2 from one_le_pow₀ hr)]
  have hbase : Real.log (1+(s:ℝ)*u*(1+J₀:ℝ)^r) ≤ 7*R^2*(((k:ℝ)+68)*R) := by
    refine (jin_base_log r hJ₁ (Nat.cast_nonneg s) (Nat.cast_nonneg u)
      (Nat.cast_le.mpr (hs.trans hsub)) (Nat.cast_le.mpr (hu.trans hsub))).trans ?_
    exact mul_le_mul hq' hlog (Real.log_nonneg (by linarith)) (by positivity)
  have hT : ((jetOrder m+f*(m-1) : ℕ):ℝ) ≤ 3*((m:ℝ)*R^40) := by
    have h₁ : (1:ℝ) ≤ m*R^40 := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hr)
    have h₃ : (jetOrder m : ℝ) < (m:ℝ)*R^40+1 :=
      Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^40 by positivity)
    have h₄ : (f:ℝ) ≤ R^40 := by
      have h2 : 2 ≤ R := (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k+65 ≠ 0)).trans hp
      exact (Nat.cast_le.mpr hf).trans (he.trans ((show 2*R ≤ R^2 by nlinarith).trans
        (pow_le_pow_right₀ hr (by decide))))
    have h₅ := mul_le_mul h₄ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) (by positivity)
    rw [Nat.cast_add,Nat.cast_mul]
    linarith only [h₁,h₃,h₅]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  refine (mul_le_mul hT hbase (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    (by positivity)).trans ?_
  calc
    _ = (m:ℝ)*R^43*(21*((k:ℝ)+68)) := by ring
    _ ≤ (m:ℝ)*R^43*(R*Real.log 2) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hc) (by positivity)
    _ = Real.log 2 * ((m:ℝ)*R^44) := by ring

open Q484.Stopping Q484.Smooth Q484.Compression Q484.Upper
open scoped Classical
set_option maxHeartbeats 2400000
theorem entry75JinRightCost {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := m * ⌈R⌉₊^(k+65)
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → β)
    (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) *
      (Fintype.card (P ⊕ (Fin k → β)) : ℝ) *
      (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ (jetOrder m + full.card * (m-1)) ≤
      (2:ℝ)^((m:ℝ)*R^44) := by
  filter_upwards [scale.m_top.eventually (jinMaskBudget k),
    nodeSelectionScale scale (Fin d) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    target_rows_real scale (by omega : 0 < k),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i hb hs hf hn hr
  intro m β R J₀ P full
  have hR : 2 ≤ R := hr
  have h2 : 2 ≤ ⌈R⌉₊ := by exact_mod_cast (hR.trans (Nat.le_ceil R))
  have hs' : Fintype.card ↥(allSelections (Fin k) (β × Fin d)) ≤ ⌈R⌉₊ :=
    Nat.cast_le (α:=ℝ) |>.mp ((show _ ≤ R by simpa only [Real.rpow_one] using hs.1).trans (Nat.le_ceil R))
  have hf' : Fintype.card (Fin k → β) ≤ ⌈R⌉₊ := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact Nat.cast_le (α:=ℝ) |>.mp ((h.trans (by simpa only [Real.rpow_one] using hf.1 : _ ≤ R)).trans (Nat.le_ceil R))
  have hu : Fintype.card P ≤ ⌈R⌉₊ := by
    unfold P
    rw [Fintype.card_coe,Finset.card_compl]
    exact (Nat.sub_le _ _).trans hs'
  have hp : ⌈R⌉₊^2 ≤ ⌈R⌉₊^(k+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have he : ⌈R⌉₊ + ⌈R⌉₊ ≤ ⌈R⌉₊^2 := by nlinarith
  apply hb
  · exact hs'.trans ((Nat.le_add_right _ _).trans (he.trans hp))
  · rw [Fintype.card_sum]
    exact (Nat.add_le_add hu hf').trans (he.trans hp)
  · simpa only [full,collapsedFull,Finset.card_map,Finset.card_univ] using hf'
  · have h : Fintype.card (Fin k × β) ≤ ⌈R⌉₊ :=
      Nat.cast_le (α:=ℝ) |>.mp ((show _ ≤ R from hn).trans (Nat.le_ceil R))
    exact h.trans ((Nat.le_add_right _ _).trans he)
#print axioms entry75JinRightCost
end Q484.PositiveSection


