import Q484.Charts25.Character

open Filter
namespace Q484.ChartFull

/-- The index is independent of the exponent sequence and of the choice
of positive scale power. -/
theorem character_cutoff_inner_rate (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (T : ℝ) :
    ∀ᶠ j in atTop, ∀ (b : ℕ), 1 ≤ b → ∀ (M : ℕ → ℕ),
      (2 * (R j ^ b)⁻¹) ^ M j ≤ Real.exp (-T * (M j : ℝ)) := by
  filter_upwards [hR.eventually (eventually_ge_atTop (max 1 (2 / Real.exp (-T))))]
    with j hj
  intro b hb M
  have hr : 1 ≤ R j := (le_max_left _ _).trans hj
  have hpow : R j ≤ R j ^ b := le_self_pow₀ hr (by omega)
  have hpos : 0 < R j ^ b := lt_of_lt_of_le zero_lt_one (hr.trans hpow)
  have hbound : 2 / Real.exp (-T) ≤ R j ^ b :=
    ((le_max_right _ _).trans hj).trans hpow
  have hbase : 2 * (R j ^ b)⁻¹ ≤ Real.exp (-T) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ (Real.exp_pos _)).mp hbound
  rw [mul_comm (-T), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (inv_nonneg.mpr hpos.le)) hbase _

end Q484.ChartFull
