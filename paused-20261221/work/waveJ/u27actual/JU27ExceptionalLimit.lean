import JU27Sample

open Filter Asymptotics

namespace Q484.U27Actual

theorem sample_budget_isLittleO :
    (fun m : ℕ =>
      let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
      let B := ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊
      (((k + 1) * (2 * B + 1) : ℕ) : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/10 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hl.bound (show 0 < ε * Real.log 2 / 6 by positivity)] with m hm hlog
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by linarith
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hml : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm₂
  have hr : 1 ≤ Real.log m / Real.log 2 := (le_div_iff₀ h₂).mpr (by simpa using hml)
  have hp : 1 ≤ (m : ℝ) ^ (9/10 : ℝ) :=
    Real.one_le_rpow hm₁ (by norm_num)
  change ‖Real.log (m : ℝ)‖ ≤ ε * Real.log 2 / 6 * ‖(m : ℝ) ^ (1/10 : ℝ)‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h₂.le.trans hml),
    abs_of_nonneg (Real.rpow_nonneg hm₀ _)] at hlog
  have hk : (⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ : ℝ) + 1 ≤
      ε / 3 * (m : ℝ) ^ (1/10 : ℝ) := by
    calc
      _ ≤ 19/20 * (Real.log m / Real.log 2) + 1 :=
        add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (zero_le_one.trans hr))) le_rfl
      _ ≤ 2 * (Real.log m / Real.log 2) := by linarith
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ h₂]
        linarith
  have hB : 2 * (⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊ : ℝ) + 1 ≤
      3 * (m : ℝ) ^ (9/10 : ℝ) := by
    linarith [Nat.floor_le (show 0 ≤ (m : ℝ) ^ (9/10 : ℝ) by positivity)]
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg hm₀]
  push_cast
  calc
    _ ≤ ε / 3 * (m : ℝ) ^ (1/10 : ℝ) * (3 * (m : ℝ) ^ (9/10 : ℝ)) :=
      mul_le_mul hk hB (by positivity) (by positivity)
    _ = ε * ((m : ℝ) ^ (1/10 : ℝ) * (m : ℝ) ^ (9/10 : ℝ)) := by ring
    _ = ε * (m : ℝ) := by
      rw [← Real.rpow_add (show (0 : ℝ) < m by linarith),
        show (1/10 : ℝ) + 9/10 = 1 by norm_num, Real.rpow_one]

theorem sample_remaining_loss (s : ℕ → Finset ℤ) :
    (fun m : ℕ =>
      let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
      let H := (2 : ℕ)^k - 1
      let B := ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊
      (((s m).card - (s m \ exceptional H B).card : ℕ) : ℝ)) =o[atTop]
        (fun m : ℕ => (m : ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [sample_budget_isLittleO.bound hε] with m hm
  refine le_trans ?_ hm
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr
  have h := (sample_exceptional m).2.2.1 (s m)
  omega

end Q484.U27Actual
