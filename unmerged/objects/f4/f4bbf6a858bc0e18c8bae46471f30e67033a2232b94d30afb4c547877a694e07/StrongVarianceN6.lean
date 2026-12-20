import Mathlib

namespace Q484.Unnumbered

theorem strongVarianceN6 {Y : Type} [MetricSpace Y] (f : Y → ℝ) (b : Y)
    (hb : ∀ y, f b ≤ f y)
    (hc : ∀ u v (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w,
      f w ≤ (1-t)*f u + t*f v - t*(1-t)*dist u v ^ 2)
    (y : Y) : f b + dist b y ^ 2 ≤ f y := by
  by_contra! h
  have he : 0 < f b + dist b y ^ 2 - f y := sub_pos.mpr h
  have hd : 0 < 2 * (dist b y ^ 2 + 1) := by positivity
  let t := (f b + dist b y ^ 2 - f y) / (2 * (dist b y ^ 2 + 1))
  have ht : 0 < t := div_pos he hd
  have ht' : t ≤ 1 := by
    apply (div_le_iff₀ hd).2
    nlinarith [hb y, sq_nonneg (dist b y)]
  obtain ⟨w, hw⟩ := hc b y t ht.le ht'
  have hmul : t * (2 * (dist b y ^ 2 + 1)) = f b + dist b y ^ 2 - f y :=
    div_mul_cancel₀ _ hd.ne'
  have hlt : f y + t * dist b y ^ 2 < f b + dist b y ^ 2 := by
    nlinarith [mul_nonneg ht.le (sq_nonneg (dist b y))]
  nlinarith [hb w, mul_lt_mul_of_pos_left hlt ht]

#print axioms strongVarianceN6
end Q484.Unnumbered
