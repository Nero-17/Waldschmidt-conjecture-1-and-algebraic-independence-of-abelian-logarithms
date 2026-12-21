import Q484.Main.Corpet
open Filter Topology
namespace Q484.Main
theorem JPGeoThreshold {ρ c : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (d x : ℕ → ℝ)
    (hl : ∀ᶠ j in atTop, c ≤ d j)
    (hu : ∀ᶠ j in atTop, d j ≤ (ρ ^ n)⁻¹ * x j) :
    ∀ᶠ j in atTop, c * ρ ^ n ≤ x j := by
  filter_upwards [hl, hu] with j hj hk
  have h := hj.trans hk
  rw [← div_eq_inv_mul] at h
  exact (le_div_iff₀ (pow_pos hρ n)).mp h

theorem JPGeoThreshold_eventually_zero {ρ c : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (hc : 0 < c) (d x : ℕ → ℝ)
    (h : ∀ᶠ j in atTop, (d j = 0 ∧ x j = 0) ∨
      (c ≤ d j ∧ d j ≤ (ρ ^ n)⁻¹ * x j))
    (hx : Tendsto x atTop (𝓝 0)) :
    ∀ᶠ j in atTop, x j = 0 := by
  filter_upwards [h, hx.eventually (gt_mem_nhds (mul_pos hc (pow_pos hρ n)))]
    with j hj hk
  rcases hj with hzero | ⟨hl, hu⟩
  · exact hzero.2
  · have hb := hl.trans hu
    rw [← div_eq_inv_mul] at hb
    exact False.elim (not_lt_of_ge ((le_div_iff₀ (pow_pos hρ n)).mp hb) hk)
end Q484.Main
