import Q484.JointCrystal.ManyPairRightPrecision
namespace Q484.JointCrystal
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 1200000

theorem manyPairCommonSlack {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {α : ℝ} (ha : 0 < α) (k : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let P := precision α m (deg i)
    let local₀ := (m:ℝ) * R^(c+1)
    0 ≤ local₀ ∧ local₀ * k ≤ 40*(P-P/2) ∧
    (∀ r : ℝ, c+2 ≤ r → local₀*((k:ℝ)+1) ≤ (m:ℝ)*R^r) ∧
    local₀*((k:ℝ)+1) ≤ P := by
  filter_upwards [(paper.R_D (c+2) (show 0 < 2*α by positivity)).def zero_lt_one,
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop ((k:ℝ)+1))] with i small big
  intro m R P local₀
  have hR : 0 < R := smoothR_pos _
  have h₁ : 1 ≤ R := (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans big
  have hn : 0 ≤ local₀ := by unfold local₀; positivity
  have h₂ : local₀*((k:ℝ)+1) ≤ (m:ℝ)*R^(c+2) := by
    rw [show c+2 = c+1+1 by ring,Real.rpow_add_one hR.ne',← mul_assoc]
    exact mul_le_mul_of_nonneg_left big hn
  have h₃ : R^(c+2) ≤ (deg i:ℝ)^(2*α) := by
    change ‖R^(c+2)‖ ≤ 1 * ‖(deg i:ℝ)^(2*α)‖ at small
    rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
      abs_of_nonneg (by positivity),one_mul] at small
  have h₄ : local₀*((k:ℝ)+1) ≤ P := h₂.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m))
  refine ⟨hn,?_,fun r hr => h₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h₁ hr) (Nat.cast_nonneg m)),h₄⟩
  have hp : 0 ≤ P := by unfold P precision; positivity
  linarith only [hn,h₄,hp]
#print axioms manyPairCommonSlack
end Q484.JointCrystal
