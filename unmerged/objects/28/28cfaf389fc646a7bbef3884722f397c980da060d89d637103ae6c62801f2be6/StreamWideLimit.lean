import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget
import Q484.SingleCrystal.StreamPrincipalSize
namespace Q484.SingleCrystal
open Q484.Scales Filter

theorem streamWideLimit {m D : ℕ → ℕ} (h : PaperScale m D)
    {k bound : ℕ} (hk : 0 < k) (hb : 2 ≤ bound) (p : ℕ) (c a : ℝ) :
    ∀ᶠ i in atTop, ∀ t : ℕ, (t:ℝ) ≤ precision a (m i) (D i)*smoothR (m i)^c →
      t*(2*p+15)+1 ≤ (m i)^bound ∧ t*(2*p+15) ≤ 2^(auxU k (m i)) := by
  filter_upwards [h.precision_square a (c+1),
    (smooth_top.comp h.m_top).eventually (eventually_gt_atTop ((2*p+15:ℕ):ℝ)),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_gt_atTop 0),
    h.m_top.eventually (grid_size hk 2)] with i hs hr hm hD hu
  intro t ht
  have hR := smoothR_pos (m i)
  have hm' : (0:ℝ) < m i := by exact_mod_cast (show 0 < m i from hm)
  have hsq : precision a (m i) (D i)*smoothR (m i)^c*smoothR (m i) ≤ (m i:ℝ)^2 := by
    simpa only [Real.rpow_add hR,
      Real.rpow_one,mul_assoc] using hs
  have hlt : (t:ℝ)*((2*p+15:ℕ):ℝ) < (m i:ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
      (lt_of_lt_of_le (mul_lt_mul_of_pos_left hr
        (mul_pos (show 0 < precision a (m i) (D i) by unfold precision; positivity) (Real.rpow_pos_of_pos hR c))) hsq)
  have hn : t*(2*p+15) < (m i)^2 := by exact_mod_cast hlt
  exact ⟨(Nat.succ_le_of_lt hn).trans (pow_le_pow_right₀ hm hb),hn.le.trans hu⟩

#print axioms streamWideLimit

set_option maxHeartbeats 2000000
theorem streamWideSize {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (e : ℕ) {a : ℝ} (ha : 0 < a) (β r : ℝ) (hr : r+1 < β) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    ∀ {t bits degree : ℕ}, 3 ≤ t → (t:ℝ) ≤ precision a (m i) (D i)*smoothR (m i)^r →
      bits+1 ≤ U → degree ≤ (m i)^e →
    let sz := ((t*(16*U):ℕ):ℝ)
    1 ≤ sz ∧ (degree:ℝ) ≤ 2^sz ∧ 3*(bits:ℝ)+2*U ≤ sz ∧
      sz + 3*((U^100:ℕ):ℝ)*sz ≤ precision a (m i) (D i)/2 * smoothR (m i)^(β-1) := by
  filter_upwards [(h.U_R k 101 (show 0 < β-1-r by linarith)).def (show (0:ℝ) < 1/128 by norm_num),
    h.m_top.eventually (coordinate_half hk e)] with i hab hf
  intro U t bits degree ht htop hn hd sz
  have hU : 1 ≤ U := by omega
  have hu : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hsz : 16*U ≤ t*(16*U) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by unfold sz; exact_mod_cast (by omega : 1 ≤ t*(16*U)),?_,?_,?_⟩
  · unfold sz
    rw [Real.rpow_natCast]
    exact_mod_cast hd.trans (hf.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show auxU k (m i)/2 ≤ t*(16*U) by change U/2 ≤ _; omega)))
  · unfold sz
    exact_mod_cast (by omega : 3*bits+2*U ≤ t*(16*U))
  · have h100 : 1 ≤ (U:ℝ)^100 := one_le_pow₀ hu
    have hR := smoothR_pos (m i)
    have hp : 0 ≤ precision a (m i) (D i) := by unfold precision; positivity
    have h101 : (U:ℝ)^101 ≤ 1/128 * smoothR (m i)^(β-1-r) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        abs_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_natCast, Nat.cast_ofNat] using hab
    rw [Real.rpow_sub hR,← mul_div_assoc] at h101
    have hpow : 128*(U:ℝ)^101*smoothR (m i)^r ≤ smoothR (m i)^(β-1) := by
      linarith only [(le_div_iff₀ (Real.rpow_pos_of_pos hR r)).mp h101]
    have hsz' : sz = (t:ℝ)*(16*U) := by simp only [sz,Nat.cast_mul,Nat.cast_ofNat]
    rw [hsz',Nat.cast_pow]
    calc
      _ ≤ 64*(U:ℝ)^101*t := by
        linarith only [mul_le_mul_of_nonneg_right h100 (show 0 ≤ (t:ℝ)*U by positivity)]
      _ ≤ 64*(U:ℝ)^101*(precision a (m i) (D i)*smoothR (m i)^r) :=
        mul_le_mul_of_nonneg_left htop (by positivity)
      _ ≤ _ := by

        linarith only [mul_le_mul_of_nonneg_left hpow hp]

#print axioms streamWideSize
end Q484.SingleCrystal

