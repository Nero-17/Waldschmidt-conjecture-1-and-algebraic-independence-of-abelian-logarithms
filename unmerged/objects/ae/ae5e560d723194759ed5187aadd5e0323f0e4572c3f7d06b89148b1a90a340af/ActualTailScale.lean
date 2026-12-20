import Q484.SignedFull.ActualTailBudget
import Q484.Scales.Absorption

namespace Q484.ReceivingFull
open Q484.Scales Filter
set_option maxHeartbeats 2200000

theorem actual_tail_scale {m D : ℕ → ℕ} (scale : PaperScale m D) {α : ℝ} (ha : 0 < α)
    (H δ c : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∀ᶠ i in atTop,
    let J := jetOrder (m i)
    let P := precision α (m i) (D i)
    let R := smoothR (m i)
    let A := max J ⌈44 * P⌉₊
    A = ⌈44 * P⌉₊ ∧ A ≤ ⌈82 * P⌉₊ ∧
    ((2*(A+J)+A+(A+J) : ℕ):ℝ) ≤ P * R ∧
    ∀ bits d : ℕ, (bits:ℝ) ≤ m i * R^c → (d:ℝ) ≤ m i * R^c →
      bits * Real.log 2 + d * Real.log (max 1 H) + J * Real.log (1/δ) ≤
        2 * P * Real.log 2 := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hH := Real.log_nonneg (le_max_left (1:ℝ) H)
  have hδ := Real.log_nonneg ((one_le_div hd).mpr hd1)
  have ha₂ : 0 < 2*α := by positivity
  filter_upwards [scale.jet_order,
    scale.absorb 0 2 0 40 ha₂,
    scale.absorb 0 ((Real.log 2 + Real.log (max 1 H))/Real.log 2) 0 c ha₂,
    scale.absorb 0 (2 * Real.log (1/δ)/Real.log 2) 0 40 ha₂,
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 183)]
    with i hj hjet hcoef hrad hm hD hr
  intro J P R A
  simp only [Real.rpow_zero,mul_one,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hjet hrad
  simp only [Real.rpow_zero,mul_one] at hcoef
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hD) ha₂.le)
  have hJ : (J:ℝ) ≤ P := hj.2.trans (by
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hjet (Nat.cast_nonneg _))
  have hA := actual_tail_degree J P (by linarith) hJ
  have hR : 183 ≤ R := hr
  have hJ' : J ≤ ⌈44 * P⌉₊ := (Nat.cast_le (α := ℝ)).mp
    ((show (J:ℝ) ≤ 44 * P by linarith).trans (Nat.le_ceil _))
  refine ⟨max_eq_right hJ',hA.1,hA.2.trans ?_,?_⟩
  · nlinarith
  intro bits d hb hdg
  have hc : (m i:ℝ) * R^c * (Real.log 2 + Real.log (max 1 H)) ≤ P * Real.log 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h₂] at hcoef
    unfold P precision R
    convert mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (α:=ℝ) (m i)) using 1 <;> ring
  have hδ' : 2 * (m i:ℝ) * R^40 * Real.log (1/δ) ≤ P * Real.log 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h₂] at hrad
    unfold P precision R
    convert mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg (α:=ℝ) (m i)) using 1 <;> ring
  have hsum := add_le_add (mul_le_mul_of_nonneg_right hb h₂.le) (mul_le_mul_of_nonneg_right hdg hH)
  have hjl : (J:ℝ) * Real.log (1/δ) ≤ P * Real.log 2 :=
    (mul_le_mul_of_nonneg_right hj.2 hδ).trans hδ'
  linarith

#print axioms actual_tail_scale
end Q484.ReceivingFull
