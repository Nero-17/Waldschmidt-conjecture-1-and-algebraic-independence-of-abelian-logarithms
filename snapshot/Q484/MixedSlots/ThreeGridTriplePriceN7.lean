import Q484.MixedSlots.ThreeGridTransportCostN7

namespace Q484.MixedSlots

theorem threeGridTriplePriceN7 {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (N : ℕ) (hN : 0 < N) :
    Real.log (C / (δ / (3 * (N : ℝ))) ^ 3) =
      Real.log (C / (δ / 3) ^ 3) + 3 * Real.log N := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hd : δ ≠ 0 := hδ.ne'
  have e : C / (δ / (3 * (N : ℝ))) ^ 3 = C / (δ / 3) ^ 3 * (N : ℝ) ^ 3 := by
    field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

end Q484.MixedSlots
