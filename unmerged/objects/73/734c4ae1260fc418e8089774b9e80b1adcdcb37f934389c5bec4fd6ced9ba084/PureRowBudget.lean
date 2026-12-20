import Q484.QuantFull.SourceApproxRow
import Q484.ReceivingFull.PointScale
import Q484.Scales.Absorption

namespace Q484.QuantTheta
open Q484.Scales Q484.ReceivingFull Filter
set_option maxHeartbeats 1800000
theorem pureRowBudget {m D : ℕ → ℕ} (h : PaperScale m D) {l : ℕ}
    (v : Fin l → Fin l → ℂ) (b : ℕ) (t : ℝ) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let B := (m j : ℝ)^4
    let J := jetOrder (m j)
    1 ≤ B ∧ (∀ i, (J:ℝ) * ‖v i‖ ≤ 1 / R^(b+1) * B) ∧
    (1/2:ℝ)^⌈(m j:ℝ)*R^(max t 105+1)⌉₊ * B^J ≤ (2:ℝ)^(-((m j:ℝ)*R^t)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [h.jet_order, h.precision_square 0 ((40:ℕ):ℝ),
    h.precision_square 0 ((b+1:ℕ):ℝ), point_scale h 4 (2 / Real.log 2) (z:=65) le_rfl,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop ‖v‖),
    h.m_top.eventually (eventually_ge_atTop 1)] with j hj hj' hb hlog hR hv hm
  intro R B J
  change ‖v‖ ≤ (m j:ℝ) at hv
  have hm' : 1 ≤ (m j:ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hr : 2 ≤ R := hR
  have hr₁ : 1 ≤ R := le_trans (by norm_num) hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hJ : (J:ℝ) ≤ (m j:ℝ)^2 := by
    have hn : jetOrder (m j) ≤ m j ^ 2 := by
      apply Nat.ceil_le.mpr
      simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast,Nat.cast_pow] using hj'
    exact_mod_cast hn
  have hrad : R^(b+1) ≤ (m j:ℝ) := by
    apply le_of_mul_le_mul_left _ hm₀
    rw [← sq]
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast] using hb
  have hB : 1 ≤ B := one_le_pow₀ hm'
  refine ⟨hB, ?_, sourceApproxBudget (zero_le_one.trans hB) ?_⟩
  · intro i
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul (mul_le_mul hJ ((norm_le_pi_norm v i).trans hv) (norm_nonneg _)
      (by positivity)) hrad (by positivity) (mul_nonneg (sq_nonneg _) hm₀.le)).trans ?_
    unfold B
    exact le_of_eq (by ring)
  · have hlog' : 2 * Real.log B ≤ R^(65:ℝ) * Real.log 2 := by
      simp only [Nat.cast_pow] at hlog
      rw [div_mul_eq_mul_div,div_le_iff₀ h₂] at hlog
      change 2 * (1 + Real.log B) ≤ R^(65:ℝ) * Real.log 2 at hlog
      linarith
    have hgap : R^(105:ℝ) + R^t ≤ R^(max t 105+1) := by
      rw [Real.rpow_add hr₀, Real.rpow_one]
      refine (add_le_add (Real.rpow_le_rpow_of_exponent_le hr₁ (le_max_right t 105))
        (Real.rpow_le_rpow_of_exponent_le hr₁ (le_max_left t 105))).trans ?_
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    apply (Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hB) _) (by positivity)).mp
    rw [Real.log_pow, Real.log_rpow (by norm_num)]
    calc
      _ ≤ 2 * (m j:ℝ) * R^40 * Real.log B := mul_le_mul_of_nonneg_right hj.2 (Real.log_nonneg hB)
      _ = (m j:ℝ) * R^40 * (2 * Real.log B) := by ring
      _ ≤ (m j:ℝ) * R^40 * (R^(65:ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = (m j:ℝ) * R^(105:ℝ) * Real.log 2 := by
        rw [show (105:ℝ) = ((40:ℕ):ℝ)+65 by norm_num, Real.rpow_add hr₀, Real.rpow_natCast]
        ring
      _ ≤ _ := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hgap) hm₀.le) h₂.le

end Q484.QuantTheta
