import Mathlib
namespace Q484.HeightFull

theorem rankMilneOrder (R : Subring ℂ) (ω : ℂ) (hω : ω ∈ R)
    (hne : ω ≠ starRingEnd ℂ ω)
    (span : ∀ z ∈ R, ∃ a c : ℤ, z = (a:ℂ) + (c:ℂ)*ω) :
    ∃ t d : ℤ, t^2 - 4*d ≠ 0 ∧ ω*ω = (t:ℂ)*ω - (d:ℂ) ∧
      starRingEnd ℂ ω = (t:ℂ) - ω ∧ ω * starRingEnd ℂ ω = (d:ℂ) := by
  obtain ⟨a,t,h⟩ := span _ (R.mul_mem hω hω)
  have hc := congrArg (starRingEnd ℂ) h
  simp only [map_mul,map_add,map_intCast] at hc
  have ht : starRingEnd ℂ ω = (t:ℂ) - ω := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (ω - starRingEnd ℂ ω) *
      (starRingEnd ℂ ω - ((t:ℂ) - ω)) = 0 by linear_combination h - hc)).resolve_left
    exact sub_ne_zero.mpr hne
  refine ⟨t,-a,?_,?_,ht,?_⟩
  · have hd : (ω - starRingEnd ℂ ω)^2 = ((t^2 - 4*(-a) : ℤ) : ℂ) := by
      rw [ht]
      push_cast
      linear_combination 4*h
    intro he
    rw [he,Int.cast_zero] at hd
    exact pow_ne_zero 2 (sub_ne_zero.mpr hne) hd
  · rw [Int.cast_neg]
    linear_combination h
  · rw [ht,Int.cast_neg]
    linear_combination -h

#print axioms rankMilneOrder
end Q484.HeightFull
