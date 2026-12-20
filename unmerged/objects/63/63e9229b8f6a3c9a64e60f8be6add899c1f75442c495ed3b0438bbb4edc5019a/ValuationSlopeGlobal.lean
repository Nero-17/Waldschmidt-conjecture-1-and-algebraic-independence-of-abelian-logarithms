import Q484.HeightFull.ValuationSlope
import Q484.HeightFull.DivisionDistributionBall
open scoped NumberField
namespace Q484.Height

open scoped Classical
variable {K E G : Type} [Field K] [CharZero K] [AddCommGroup E] [AddCommGroup G]

noncomputable def shiftedSlopeTerm (r : G → K) (a₁ : K) (p : G) : K :=
  if p = 0 then 0 else r p + a₁/2

theorem valuation_slope_all (O : ValuationSubring K) (H : AddSubgroup G)
    (π : E →+ G) (onto : Function.Surjective π)
    (b : E → K) (m : G → G → K) (r : G → K) (a₁ : K) (ha : a₁ ∈ O)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (mixed : ∀ p ∈ H, p ≠ 0 → ∀ s ∉ H, m p s - r p ∈ O)
    (outside : ∀ p ∉ H, r p = 0)
    (regular : ∀ p ∉ H, ∀ q ∉ H, p+q ∉ H → m p q ∈ O)
    {s : G} (hs : s ∉ H) (x y : E) (nx : π x ≠ 0) (ny : π y ≠ 0)
    (nr : π x + π y ≠ 0) :
    m (π x) (π y) - r (π x) - r (π y) + r (π x + π y) ∈ O := by
  by_cases hx : π x ∈ H
  · by_cases hy : π y ∈ H
    · exact formal_slope_integral O H π onto b m r _ law mixed hs hx hy nx ny nr
    rw [outside _ hy,outside _ (formal_add_outside H hx hy),sub_zero,add_zero]
    exact mixed _ hx nx _ hy
  by_cases hy : π y ∈ H
  · have he : m (π x) (π y) = m (π y) (π x) := by
      have h := law y x ny nx (by rwa [add_comm])
      rw [add_comm y x,law x y nx ny nr] at h
      linear_combination -h
    rw [he, outside _ hx, outside _ (by rw [add_comm]; exact formal_add_outside H hy hx),
      sub_zero, add_zero]
    exact mixed _ hy ny _ hx
  rw [outside _ hx, outside _ hy,sub_zero,sub_zero]
  by_cases hr : π x + π y ∈ H
  · have h := law (x+y) (-y) (by rwa [map_add]) (by simpa using ny) (by simpa using nx)
    rw [add_neg_cancel_right, map_add, map_neg, law x y nx ny nr] at h
    have hy' := axis y (-y) (Or.inr (Or.inr (by simp)))
    have hz := axis 0 0 (Or.inl (map_zero π))
    rw [zero_add] at hz
    rw [add_neg_cancel] at hy'
    have he : m (π x) (π y) = -a₁ - m (π x + π y) (-π y) := by
      linear_combination h - hy' + hz
    rw [he,show -a₁ - m (π x + π y) (-π y) + r (π x + π y) =
      -a₁ - (m (π x + π y) (-π y) - r (π x + π y)) by ring]
    exact O.sub_mem (O.toSubring.neg_mem ha) (mixed _ hr nr _ (by simpa using hy))
  rw [outside _ hr,add_zero]
  exact regular _ hx _ hy hr

end Q484.Height
