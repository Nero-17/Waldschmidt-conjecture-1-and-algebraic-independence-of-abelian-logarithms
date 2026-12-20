import Mathlib
namespace Q484.CrystalFull

theorem jetSurcharge (J : ℕ) {C W₁ D₁ bound : ℝ} (hc : 0 ≤ C)
    (hw : W₁ ≤ (2:ℝ)^C) (hd : D₁ ≤ (2:ℝ)^C) (hb : bound ≤ (2:ℝ)^C) :
    Real.logb 2 (max 1 ((max 1 (max W₁ (max D₁ bound))*2)^J))/40 ≤ (J:ℝ)*(C+1)/40 := by
  have h : max 1 (max W₁ (max D₁ bound)) ≤ (2:ℝ)^C :=
    max_le (Real.one_le_rpow (by norm_num) hc) (max_le hw (max_le hd hb))
  have he : max 1 ((max 1 (max W₁ (max D₁ bound))*2)^J) ≤ (2:ℝ)^((J:ℝ)*(C+1)) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [mul_comm (J:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (by norm_num)) J
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hl
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl)
    (by norm_num)

theorem jetSurcharge_ceil (E D J : ℕ) (W target M : ℝ) {L C W₁ D₁ bound : ℝ}
    (hL : 0 < L) (hc : 0 ≤ C) (hw : W₁ ≤ (2:ℝ)^C)
    (hd : D₁ ≤ (2:ℝ)^C) (hb : bound ≤ (2:ℝ)^C) :
    let P := target + Real.logb 2 (max 1 ((max 1 (max W₁ (max D₁ bound))*2)^J))/40
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    H ≤ ⌈(W*(E*(D+J+1) : ℕ) + 40*target + (J:ℝ)*(C+1) + Real.logb 2 (max 1 M))/L⌉₊ := by
  intro P H
  apply Nat.ceil_le_ceil
  apply div_le_div_of_nonneg_right _ hL.le
  unfold P
  linarith only [jetSurcharge J hc hw hd hb]

#print axioms jetSurcharge_ceil
end Q484.CrystalFull
