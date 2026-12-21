import Q484.Charts25.Character

open Filter
namespace Q484.ChartFull

/-- A common starting index for finitely many chart estimates, with the
frequency and its real bound chosen only after the index. -/
theorem common_character_cutoff_index {ι : Type} [Fintype ι] {n b : ℕ}
    (hb : 1 ≤ b) (R : ℕ → ℝ) (M : ℕ → ℕ)
    (hR : Tendsto R atTop atTop)
    (hM : Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop)
    (P : ι → ℕ → (Fin n → ℤ) → ℝ → Prop)
    (hP : ∀ i, ∀ᶠ j in atTop, ∀ (m : Fin n → ℤ) (L : ℝ),
      1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) → P i j m L)
    (T : ℝ) :
    ∃ J : ℕ, ∀ j ≥ J,
      0 < (R j ^ b)⁻¹ ∧ 4 * (R j ^ b)⁻¹ ≤ 1 ∧
      1 ≤ (M j : ℝ) ∧ T ≤ (M j : ℝ) * (R j ^ b)⁻¹ ∧
      ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L →
        (∀ k, ‖(m k : ℂ)‖ ≤ L) → ∀ i, P i j m L := by
  apply eventually_atTop.1
  filter_upwards [hR.eventually (eventually_ge_atTop 4),
    hM.eventually (eventually_ge_atTop (max 1 T)),
    eventually_all.mpr hP] with j hr hm hp
  have hrb : 4 ≤ R j ^ b :=
    hr.trans (le_self_pow₀ (show 1 ≤ R j by linarith) (by omega))
  have hpos : 0 < R j ^ b := by linarith
  have hsmall : 4 * (R j ^ b)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hrb
  have hprod : max 1 T ≤ (M j : ℝ) * (R j ^ b)⁻¹ := hm
  refine ⟨inv_pos.mpr hpos, hsmall, ?_, (le_max_right _ _).trans hprod,
    fun m L hL hfreq i => hp i m L hL hfreq⟩
  exact ((le_max_left _ _).trans hprod).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))

end Q484.ChartFull
