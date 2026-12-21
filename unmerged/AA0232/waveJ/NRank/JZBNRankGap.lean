import Mathlib
namespace Q484.JTNRank
theorem actual_DY_log (s d t : ℕ) (hd : 0 < d) :
    Real.logb 2 (Fintype.card ((Fin t → Fin 3 → Fin s → Fin 2) ×
      (Fin t → Fin 2 → Fin d)) : ℝ) =
      (t : ℝ) * (3 * (s : ℝ) + 2 * Real.logb 2 (d : ℝ)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have h₂ : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold Real.logb
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  push_cast
  field_simp
  <;> ring

theorem atg_system_gap {ι : Type*} [Nonempty ι] (Z : ι → ℝ)
    (s d t : ℕ) (hd : 0 < d) (Y γ E α β diam delta : ℝ)
    (hs : ∀ i, Z i ≤ Y - t * γ / 2 + E)
    (cmp : (1 - α - β) * Y - (⨆ i, Z i) ≤
      (α + β) * diam * Real.logb 2 (Fintype.card ((Fin t → Fin 3 → Fin s → Fin 2) ×
      (Fin t → Fin 2 → Fin d)) : ℝ) + delta * Real.logb 2 3) :
    (t : ℝ) * γ / 2 ≤ E + (α + β) * Y +
      (α + β) * diam * (t * (3 * (s : ℝ) + 2 * Real.logb 2 (d : ℝ))) + delta * Real.logb 2 3 := by
  rw [actual_DY_log s d t hd] at cmp
  have upper : (⨆ i, Z i) ≤ Y - t * γ / 2 + E := ciSup_le hs
  linarith only [upper, cmp]

theorem atgAlphaRelativeResidual {L Y U : ℝ}
    (hL : 0 ≤ L) (hY : 0 < Y)
    (herr : L / Y ≤ (2 : ℝ) ^ (-(U ^ 350))) :
    Real.logb 2 (1 + 3 * L / Y) ≤
      (3 / Real.log 2) * (2 : ℝ) ^ (-(U ^ 350)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < 1 + 3 * L / Y := by positivity
  unfold Real.logb
  calc
    _ ≤ ((1 + 3 * L / Y) - 1) / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hp) hlog.le
    _ = (3 / Real.log 2) * (L / Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left herr (by positivity)
end Q484.JTNRank
