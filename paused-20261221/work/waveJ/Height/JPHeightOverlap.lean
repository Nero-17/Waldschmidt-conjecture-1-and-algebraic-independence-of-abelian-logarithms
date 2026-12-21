import JMHeightRing

namespace Q484.Height.SegreChart
open MvPolynomial
variable {I J : Type} {K : Type} [Field K] {a : I} {b : J}
  [DecidableEq I] [DecidableEq J] {R : Type} [CommRing R] [Algebra K R]

noncomputable def overlapValue (a : I) (b : J)
    (f : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] R)
    (i : I) (j : J) : R := f (chartMap K a b (chartCoord K a b i j))

variable (f : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] R)

theorem overlapValue_mul (i c : I) (j d : J) :
    overlapValue a b f i j * overlapValue a b f c d =
      overlapValue a b f i d * overlapValue a b f c j := by
  simpa only [overlapValue, map_mul] using congrArg f (chartMap_overlap K a b i c j d)

theorem overlapValue_units (c : I) (d : J) (h : IsUnit (overlapValue a b f c d)) :
    IsUnit (overlapValue a b f c b) ∧ IsUnit (overlapValue a b f a d) := by
  have e := overlapValue_mul f c a d b
  have e0 : overlapValue a b f a b = 1 := by simp [overlapValue, chartCoord]
  rw [e0, mul_one] at e
  rw [e] at h
  have split (x y : R) (u : IsUnit (x * y)) : IsUnit x := by
    have hxy : x * (y * (↑(u.unit⁻¹) : R)) = 1 := by
      rw [← mul_assoc]
      exact u.unit.mul_inv
    exact ⟨⟨x, y * (↑(u.unit⁻¹) : R), hxy, (mul_comm _ _).trans hxy⟩, rfl⟩
  constructor
  · exact split _ _ h
  · rw [mul_comm] at h
    exact split _ _ h

theorem overlapValue_transition (i c : I) (j d : J) (h : IsUnit (overlapValue a b f c d)) :
    overlapValue a b f i j * (↑(h.unit⁻¹) : R) =
      (overlapValue a b f i d * (↑(h.unit⁻¹) : R)) *
      (overlapValue a b f c j * (↑(h.unit⁻¹) : R)) := by
  have e : overlapValue a b f c d * (↑(h.unit⁻¹) : R) = 1 := h.unit.mul_inv
  calc
    _ = (overlapValue a b f i j * overlapValue a b f c d) * (↑(h.unit⁻¹) : R) ^ 2 := by
      rw [pow_two, ← mul_assoc, mul_assoc (overlapValue a b f i j) (overlapValue a b f c d), e, mul_one]
    _ = _ := by rw [overlapValue_mul f i c j d]; ring

end Q484.Height.SegreChart
