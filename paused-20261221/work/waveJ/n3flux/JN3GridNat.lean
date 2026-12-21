import Q484.OnePlaceFull.SingleWeightedGrid

namespace Q484.OnePlaceFull

/-- The smallest positive integral side length strictly above a nonnegative
real threshold. In particular an integral threshold still costs one node. -/
theorem n3_grid_threshold_iff {threshold : ℝ} (h : 0 ≤ threshold) (size : ℕ) :
    threshold < (size : ℝ) ↔ ⌊threshold⌋₊ + 1 ≤ size := by
  exact (Nat.floor_lt h).symm

/-- Convert the original sampling inequality into the exact degree bound
used by singleWeightedGridExcluded, without changing the sampled grid. -/
theorem n3_grid_hsize {t m ℓ d₁ size : ℕ} {scale radius c : ℝ}
    (hdegree : (t : ℝ) * (((m : ℝ) * ℓ + 2) * d₁) ≤ scale * radius ^ c)
    (hnodes : scale * radius ^ c < (size : ℝ)) :
    t * ((m * ℓ + 2) * d₁) < size := by
  exact_mod_cast hdegree.trans_lt hnodes

theorem n3_grid_floor_hsize {t m ℓ d₁ : ℕ} {scale radius c : ℝ}
    (hdegree : (t : ℝ) * (((m : ℝ) * ℓ + 2) * d₁) ≤ scale * radius ^ c) :
    t * ((m * ℓ + 2) * d₁) < ⌊scale * radius ^ c⌋₊ + 1 := by
  apply n3_grid_hsize hdegree
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

end Q484.OnePlaceFull
