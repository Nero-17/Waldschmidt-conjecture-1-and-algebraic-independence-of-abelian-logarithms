import Q484.CompareFull.PrincipalNorm
import Q484.MovingCompare.Spaces
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 2500000
private theorem rightScaleLog {R x : ℝ} (hr : 10 ≤ R) (hl : 1 ≤ R * Real.log 2)
    (hx : 0 < x) (he : x ≤ Real.exp (R^2)) : Real.logb 2 x ≤ R^3 := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  have h := Real.log_le_log hx he
  rw [Real.log_exp] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg R)])

theorem chosenJointRightScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (fixed : ℕ) (C₀ C₂ : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let s := Fintype.card ↥(allSelections (Fin k) (β × Fin d))
    let t := Fintype.card (P ⊕ (Fin k → β))
    ∀ {D : ℕ}, (D:ℝ)+2 ≤ (m:ℝ)*(deg i:ℝ)^(2*Q484.MovingCompare.exponent d k)*R^C₂ →
    (1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((D:ℝ)+1)*fixed) +
      Real.logb 2 (1+(jetOrder m:ℝ))*Fintype.card (Fin k × β) ≤ R^(6:ℝ)) ∧
    Real.logb 2 ((D:ℝ)+1) ≤ R^(6:ℝ) := by
  have ht := smooth_top.comp scale.m_top
  filter_upwards [target_passive_scale scale 3 1 1, target_rows_real scale hk,
    nodeSelectionScale scale (Fin d) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    ht.eventually (eventually_ge_atTop 10), ht.eventually (eventually_ge_atTop (1/Real.log 2)),
    ht.eventually (eventually_ge_atTop C₀), ht.eventually (eventually_ge_atTop (fixed:ℝ)),
    (scale.R_D C₂ zero_lt_one).def zero_lt_one,
    (scale.D_m (2*Q484.MovingCompare.exponent d k) zero_lt_one).def zero_lt_one,
    (scale.D_m 1 zero_lt_one).def zero_lt_one] with i hs hn ha hf hr hl hC hfixed hRΔ hΔ hm
  intro m R β P s t D hD
  have hR : 10 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hlog : 1 ≤ R * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hl
  have ha' : (Fintype.card ↥(allSelections (Fin k) (β × Fin d)):ℝ) ≤ R := by
    simpa only [Real.rpow_one] using ha.1
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hc : (Fintype.card (P ⊕ (Fin k → β)):ℝ) ≤ 2*R := by
    rw [Fintype.card_sum,Nat.cast_add,two_mul]
    exact add_le_add ((Nat.cast_le.mpr
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans ha') hf'

  have hpow : R^C₂ ≤ (deg i:ℝ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (smoothR_pos (seq i)).le C₂),
      Nat.abs_cast, one_mul] using hRΔ
  have hΔ' : (deg i:ℝ)^(2*Q484.MovingCompare.exponent d k) ≤ (m:ℝ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (deg i)) (2*Q484.MovingCompare.exponent d k)),
      Nat.abs_cast, one_mul] using hΔ
  have hm' : (deg i:ℝ) ≤ (m:ℝ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul] using hm
  obtain ⟨hj,_,_,hN⟩ := hs
  have he : (D:ℝ)+1 ≤ Real.exp (R^2) := by
    refine le_trans (b := ((m^3:ℕ):ℝ)) ?_ hN
    rw [Nat.cast_pow, pow_succ, sq]
    exact (show (D:ℝ)+1 ≤ D+2 by linarith).trans (hD.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hΔ' (Nat.cast_nonneg _)) (hpow.trans hm')
        (by positivity) (by positivity)))
  have hjet : (jetOrder m:ℝ) ≤ ((m*⌈R⌉₊^(3+65):ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hR₁ (by decide : 40 ≤ 3+65)).trans
      (pow_le_pow_left₀ hR₀.le (Nat.le_ceil R) _)) (Nat.cast_nonneg _)
  have hjet' : 1+(jetOrder m:ℝ) ≤ Real.exp (R^2) := by
    refine le_trans ?_ hj
    linarith only [hjet, Nat.cast_nonneg (α:=ℝ) (m*⌈R⌉₊^(3+65)), Nat.cast_nonneg (α:=ℝ) 1]
  have hmax (x : ℝ) (hx : x ≤ 2*R) : Real.logb 2 (max 1 x) ≤ R^3 := by
    apply rightScaleLog hR hlog (by positivity)
    exact (max_le (by linarith : 1 ≤ 2*R) hx).trans
      (by nlinarith [Real.add_one_le_exp (R^2)])
  have h₁ := hmax (s:ℝ) (ha'.trans (by linarith))
  have h₂ := hmax (t:ℝ) hc
  have h₃ := hmax C₀ ((show C₀ ≤ R from hC).trans (by linarith))
  have h₄ := rightScaleLog hR hlog (by positivity) he
  have h₅ := rightScaleLog hR hlog (by positivity) hjet'
  have h₆ := mul_le_mul h₄ (show (fixed:ℝ) ≤ R from hfixed) (Nat.cast_nonneg _) (by positivity)
  have h₇ := mul_le_mul h₅ (show (Fintype.card (Fin k × β):ℝ) ≤ R from hn) (Nat.cast_nonneg _) (by positivity)
  have h₈ : R^3 ≤ R^3*R := le_mul_of_one_le_right (by positivity) hR₁
  have h₉ : 1 ≤ R^3 := one_le_pow₀ hR₁
  have h₁₀ : 6*(R^3*R) ≤ R^6 := by
    calc
      _ ≤ R^2*(R^3*R) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  rw [show R^(6:ℝ) = R^(6:ℕ) by simpa using Real.rpow_natCast R 6]
  constructor
  · linarith only [h₁,h₂,h₃,h₆,h₇,h₈,h₉,h₁₀]
  · linarith only [h₄,h₈,h₉,h₁₀]
#print axioms chosenJointRightScale
end Q484.CompareFull


