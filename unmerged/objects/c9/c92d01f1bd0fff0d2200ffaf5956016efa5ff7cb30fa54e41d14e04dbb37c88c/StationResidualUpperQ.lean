import Q484.MovingCompare.CostProfile

namespace Q484.HeightGrid
open Q484.Scales Q484.MovingCompare Filter

theorem stationResidualUpperQ {seq Δ : ℕ → ℕ} (h : PaperScale seq Δ)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := (auxU k m : ℝ)
    let q := upperQ α m (Δ i)
    0 < (m:ℝ) ∧ 0 < q ∧ (m:ℝ)*(4*u^102) ≤ q ∧
    (m:ℝ)*(4*(u^102+1)) ≤ q := by
  filter_upwards [moving_cost_profile h hk ha 1,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    h.m_top.eventually (eventually_gt_atTop 0)] with i cost hr hm
  intro m u q
  change 2 ≤ smoothR m at hr
  have hu : 8 ≤ u := cost.hu
  have hu₁ : 1 ≤ u^102 := one_le_pow₀ (by linarith)
  have hb : ((2*m:ℕ):ℝ) ≤ (m:ℝ)*smoothR m^(1:ℝ) := by
    rw [Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
  have hbig : ((2*m:ℕ):ℝ)*(4*u^102) ≤ q := cost.hbig _ hb
  rw [Nat.cast_mul, Nat.cast_ofNat] at hbig
  have hplus : (m:ℝ)*(4*(u^102+1)) ≤ q := by
    refine le_trans ?_ hbig
    rw [mul_assoc, mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact ⟨Nat.cast_pos.mpr hm, cost.hq,
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)).trans hplus, hplus⟩

end Q484.HeightGrid
