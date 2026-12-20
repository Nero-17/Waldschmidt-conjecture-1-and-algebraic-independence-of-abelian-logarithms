import Q484.Scales.Paper
import Q484.Scales.CriterionBudget

namespace Q484.Scales
open Filter

theorem PaperScale.dyadic_precision {m D : ℕ → ℕ} (h : PaperScale m D)
    {k cap c : ℕ} (hk : 0 < k) (hc : 2 ≤ cap) (hc' : c+1 ≤ cap) (β γ cost : ℝ) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let r : ℕ := 2^auxU k (m i)
    let B := (2:ℝ)^((m i)^cap)
    ∀ scale budget : ℝ, scale ≤ (m i:ℝ)^c → budget ≤ (2:ℝ)^((m i:ℝ)*R^cost) →
    1 ≤ B ∧ (2:ℝ)^(scale*R^(β+γ+2)) + 2 / (2:ℝ)^r ≤ B ∧
    (2:ℝ)^(scale*R^(β+γ+2)) ≤ 2^r ∧ budget + 2 / (2:ℝ)^r ≤ B ∧ budget ≤ 2^r := by
  have small (c : ℝ) : ∀ᶠ i in atTop, smoothR (m i)^c ≤ (1/2:ℝ)*m i := by
    have he := exp_little (F := fun i => smoothR (m i)) (G := fun i => (m i:ℝ))
      (Eventually.of_forall fun _ => smoothR_pos _)
      (tendsto_natCast_atTop_atTop.comp h.m_top) (h.log_R.trans h.log_D) c zero_lt_one
    filter_upwards [he.def (show (0:ℝ) < 1/2 by norm_num)] with i hi
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m i)),
      abs_of_nonneg (Real.rpow_nonneg (smoothR_pos (m i)).le c)] using hi
  filter_upwards [small (β+γ+2),small cost,h.m_top.eventually (grid_size hk cap),
    h.m_top.eventually (eventually_ge_atTop 2)] with i hw hb hg hm
  intro R r B scale budget hs hbudget
  have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hcap : (m i:ℝ)^2 ≤ ↑(m i^cap) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith) hc
  have hcap' : (m i:ℝ)^c * m i ≤ ↑(m i^cap) := by
    rw [← pow_succ,Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith) hc'
  have hle (y : ℝ) (hy : y ≤ (1/2:ℝ)*↑(m i^cap)) :
      (2:ℝ)^y + 2/(2:ℝ)^r ≤ B ∧ (2:ℝ)^y ≤ 2^r := by
    have hpow : (2:ℝ)^y ≤ 2^(m i^cap-1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (one_le_pow₀ (by omega)), Nat.cast_one]
      nlinarith [sq_nonneg ((m i:ℝ)-2)]
    have hp : 1 ≤ m i^cap := one_le_pow₀ (by omega)
    have hr : 2 / (2:ℝ)^r ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact le_self_pow₀ (by norm_num) (by unfold r; positivity)
    have he : B = 2^(m i^cap-1)*(2:ℝ) := by
      unfold B
      rw [← pow_succ,Nat.sub_add_cancel hp]
    refine ⟨?_,hpow.trans (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans hg))⟩
    rw [he]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m i^cap-1)]
  have h₁ := hle (scale*R^(β+γ+2)) (by
    have hh := mul_le_mul hs hw (Real.rpow_nonneg (smoothR_pos _).le _) (pow_nonneg (Nat.cast_nonneg (α := ℝ) (m i)) c)
    change scale * R^(β+γ+2) ≤ _ at hh
    linarith only [hh,hcap'])
  have h₂ := hle ((m i:ℝ)*R^cost) (by
    have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (m i))
    change (m i:ℝ) * R^cost ≤ _ at hh
    linarith only [hh,hcap])
  exact ⟨one_le_pow₀ (by norm_num),h₁.1,h₁.2,(add_le_add_left hbudget _).trans h₂.1,hbudget.trans h₂.2⟩

theorem PaperScale.dyadic_precision_scale {m D : ℕ → ℕ} (h : PaperScale m D) (α : ℝ) :
    ∀ᶠ i in atTop, precision α (m i) (D i) ≤ (m i:ℝ)^2 := by
  filter_upwards [(h.D_m (2*α) zero_lt_one).def zero_lt_one] with i hi
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m i)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (D i)) (2*α)),one_mul] at hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)

#print axioms PaperScale.dyadic_precision_scale
#print axioms PaperScale.dyadic_precision
end Q484.Scales
