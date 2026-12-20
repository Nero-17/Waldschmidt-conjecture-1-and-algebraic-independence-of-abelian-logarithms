import Q484.Scales.CoordinateDyadic
import Q484.Scales.CoordinateRatio
import Q484.Smooth.WaveTransfer

namespace Q484.CrystalFull
open Q484.Scales Q484.Smooth Filter

theorem joint_wave_window {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop, ∀ n : ℕ, ∀ t : Fin (n * gridS k (m i)) × Bool, ∀ u : ℤ,
      |u| ≤ (2 : ℤ)^waveBit t * ⌊gridY (m i)^3/2⌋₊ →
      u.natAbs < (m i)^k ∧
      ∀ r card : ℕ, 0 < card → (r : ℝ)/card ≤ (smoothR (m i)^18)⁻¹ →
      ((u.natAbs : ℝ) + k * ((2 : ℝ)^k * (k * (m i : ℝ)))) / ((m i ^ k : ℕ) : ℝ) +
        k * (3 * (2 : ℝ)^k) * ((r : ℝ) / card) ≤ ((card : ℝ)/smoothR (m i)^10)/card := by
  filter_upwards [h.coordinate_gridY_rad (show 0 < k by omega), h.coordinate_ratio_grid hk]
    with i rad ratio
  intro n t u hu
  have ht : waveBit t < gridS k (m i) :=
    ((finProdFinEquiv (m := n) (n := gridS k (m i))).symm t.1).2.isLt
  have ha : u.natAbs ≤ 2^waveBit t * ⌊gridY (m i)^3/2⌋₊ := by
    rw [← Int.natCast_natAbs] at hu
    exact_mod_cast hu
  have hb : u.natAbs ≤ 2^(gridS k (m i)-1) * ⌊gridY (m i)^3/2⌋₊ :=
    ha.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨hb.trans_lt rad, ?_⟩
  intro r card hp hr
  refine le_trans ?_ (ratio r card hp hr)
  exact add_le_add
    (div_le_div_of_nonneg_right (add_le_add (Nat.cast_le.mpr hb) le_rfl) (by positivity)) le_rfl

end Q484.CrystalFull

