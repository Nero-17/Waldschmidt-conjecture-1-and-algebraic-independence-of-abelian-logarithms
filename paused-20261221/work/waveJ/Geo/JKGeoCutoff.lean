import Q484.Charts25.CutoffBounds

open Filter
namespace Q484.PositiveSection

/-- A common index for the cutoff bounds and the interior region of any
fixed positive frame threshold, uniform in the character frequency. -/
theorem eventually_cutoff_interior (R : ℕ → ℝ) (M : ℕ → ℕ)
    {b : ℕ} (hb : 1 ≤ b) (hR : Tendsto R atTop atTop)
    (hM : Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, let η := (R j ^ b)⁻¹; 0 < η ∧ 2 * η < 1 ∧
      1 ≤ (M j : ℝ) ∧ 4 * η < δ := by
  filter_upwards [hR.eventually (eventually_ge_atTop 3),
    hR.eventually (eventually_ge_atTop (5 / δ)),
    hM.eventually (eventually_ge_atTop 1)] with j hj hd hm
  have hp : R j ≤ R j ^ b := le_self_pow₀ (by linarith) (by omega)
  have ht : 2 < R j ^ b := by linarith
  have hpos : 0 < R j ^ b := by linarith
  have hs : 2 * (R j ^ b)⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hpos).mpr (by simpa using ht)
  have hi := inv_pos.mpr hpos
  refine ⟨hi, hs, hm.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)), ?_⟩
  rw [← div_eq_mul_inv]
  have hfive := (div_le_iff₀ hδ).mp (hd.trans hp)
  exact (div_lt_iff₀ hpos).mpr (by nlinarith)

end Q484.PositiveSection
