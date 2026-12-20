import Mathlib

namespace Q484.HeightGrid
set_option maxHeartbeats 1500000

theorem matrixResidualRoom {size : ℝ} (hs : 0 ≤ size) :
    let Dhalf := 4*(size+1)
    let tol := (16*(size+1))⁻¹
    let α := (64*(size+1))⁻¹
    let β := (64*(size+1))⁻¹
    let tailBits := Real.logb 2 (64*(size+1))
    0 < Dhalf ∧ 0 < tol ∧ 0 < α ∧ 0 < β ∧
    α + (2 : ℝ)^(-tailBits) + β ≤ tol ∧
    tol < 1 ∧ (3 / Real.log 2) * tol + Dhalf⁻¹ < 1 ∧
    0 ≤ size ∧ ((3 / Real.log 2) * tol + Dhalf⁻¹) * size ≤ 1 ∧
    (∀ b : ℝ, tailBits ≤ b → α + (2 : ℝ)^(-b) + β ≤ tol) ∧
    (∀ m q : ℕ, ⌈(m:ℝ)*Dhalf⌉₊ ≤ q → (m:ℝ)*Dhalf ≤ q) := by
  intro Dhalf tol α β tailBits
  have hp : 0 < size+1 := by positivity
  have ht : 0 < tol := by unfold tol; positivity
  have hroom : α + (2 : ℝ)^(-tailBits) + β ≤ tol := by
    unfold α β tol tailBits
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity)]
    field_simp
    <;> norm_num
  have hl : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hc : 3 / Real.log 2 ≤ 6 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : (3 / Real.log 2) * tol + Dhalf⁻¹ ≤ 5 / (8*(size+1)) := by
    refine (add_le_add_left (mul_le_mul_of_nonneg_right hc ht.le) _).trans ?_
    unfold tol Dhalf
    field_simp
    <;> ring_nf <;> norm_num
  refine ⟨by unfold Dhalf; positivity, ht, by unfold α; positivity, by unfold β; positivity,
    hroom, ?_, he.trans_lt ?_, hs, (mul_le_mul_of_nonneg_right he hs).trans ?_, ?_, ?_⟩
  · unfold tol
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro b hb
    exact (add_le_add (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg hb))) le_rfl).trans hroom
  · intro m q hq
    exact Nat.ceil_le.mp hq

end Q484.HeightGrid
