import JSGeoSigned
namespace Q484.Refs25
theorem geo_clip_exact (m b k : ℤ) (hk : 0 ≤ k) :
    max m b - max (m - k) b = min k (max (m - b) 0) := by
  omega

theorem geo_clip_full_iff (m b k : ℤ) (hk : 0 < k) :
    max m b - max (m - k) b = k ↔ b ≤ m - k := by
  rw [geo_clip_exact m b k hk.le]
  omega

theorem geo_clip_min_radius (q : ℝ) (hq : 1 < q) (m b k : ℤ) (hk : 0 ≤ k) :
    min (q ^ (-(m - k))) (q ^ (-b)) =
      min (q ^ (-m)) (q ^ (-b)) * q ^ (min k (max (m - b) 0)) := by
  have hmin (a : ℤ) : min (q ^ (-a)) (q ^ (-b)) = q ^ (-(max a b)) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_right (zpow_le_zpow_right₀ hq.le (neg_le_neg h))]
    · rw [max_eq_left h, min_eq_left (zpow_le_zpow_right₀ hq.le (neg_le_neg h))]
  rw [hmin, hmin, ← geo_clip_exact m b k hk, ← zpow_add₀ (zero_lt_one.trans hq).ne']
  congr 1
  ring
#print axioms geo_clip_min_radius
end Q484.Refs25
