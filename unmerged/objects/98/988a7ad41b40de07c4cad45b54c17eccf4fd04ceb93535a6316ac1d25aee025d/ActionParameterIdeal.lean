import Mathlib
namespace Q484.HeightFull
variable {R : Type*} [CommRing R]

/-- On the chart Y = 1 of the short cubic, localize away from 1 - b Z².
The origin ideal becomes the principal ideal of the signed parameter -X. -/
theorem actionParameterIdeal (x z a b : R)
    (cubic : z = x^3 + a*x*z^2 + b*z^3) (unit : IsUnit (1-b*z^2)) :
    Ideal.span ({x,z} : Set R) = Ideal.span ({-x} : Set R) := by
  obtain ⟨v,hv⟩ := unit
  have h : z * (v : R) = x * (x^2 + a*z^2) := by
    rw [hv]
    linear_combination cubic
  have hx : x ∈ Ideal.span ({-x} : Set R) := by
    simpa using (Ideal.span ({-x} : Set R)).neg_mem
      (Ideal.subset_span (Set.mem_singleton (-x)))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro y (rfl | hy)
    · exact hx
    · rw [Set.mem_singleton_iff] at hy
      subst y
      rw [show z = (z * (v : R)) * (↑v⁻¹ : R) by rw [mul_assoc,Units.mul_inv, mul_one],h]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx)
  · apply Ideal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact (Ideal.span ({x,z} : Set R)).neg_mem (Ideal.subset_span (by simp))

#print axioms actionParameterIdeal
end Q484.HeightFull
