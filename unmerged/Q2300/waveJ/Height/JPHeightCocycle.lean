import JPHeightOverlap

namespace Q484.Height.SegreChart
open MvPolynomial
variable {I J : Type} {K : Type} [Field K] {a : I} {b : J}
  [DecidableEq I] [DecidableEq J] {R : Type} [CommRing R] [Algebra K R]
  (f : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] R)

theorem overlapValue_cocycle (i c e : I) (j d l : J)
    (h : IsUnit (overlapValue a b f c d)) (k : IsUnit (overlapValue a b f e l)) :
    IsUnit (overlapValue a b f e l * (↑(h.unit⁻¹) : R)) ∧
    (overlapValue a b f i j * (↑(h.unit⁻¹) : R)) *
      (↑((k.unit * h.unit⁻¹)⁻¹) : R) =
        overlapValue a b f i j * (↑(k.unit⁻¹) : R) := by
  refine ⟨k.mul (h.unit⁻¹).isUnit, ?_⟩
  rw [mul_assoc, ← Units.val_mul]
  simp

end Q484.Height.SegreChart
