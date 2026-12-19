import Mathlib

namespace Q484.Crystal

/-- Subtracting the scaled quartic from the scaled cubic cancels b₂ and
leaves leading coefficient 4 - 3 = 1, including in residue characteristics
two and three. -/
theorem deuring72_change_root {K : Type*} [Field K] (B : ValuationSubring K)
    (r b₂ b₄ b₆ b₈ : K) (h₂ : b₂ ∈ B) (h₄ : b₄ ∈ B)
    (h₆ : b₆ ∈ B) (h₈ : b₈ ∈ B)
    (h3 : 3*r^4 + b₂*r^3 + 3*b₄*r^2 + 3*b₆*r + b₈ ∈ B)
    (h4 : 4*r^3 + b₂*r^2 + 2*b₄*r + b₆ ∈ B) : r ∈ B := by
  rcases B.mem_or_inv_mem r with hr | hi
  · exact hr
  by_cases hz : r = 0
  · rw [hz]
    exact B.zero_mem
  have eq : r =
      (4*r^3 + b₂*r^2 + 2*b₄*r + b₆) * (r⁻¹)^2 -
      (3*r^4 + b₂*r^3 + 3*b₄*r^2 + 3*b₆*r + b₈) * (r⁻¹)^3 +
      b₄ * r⁻¹ + (b₆ + b₆) * (r⁻¹)^2 + b₈ * (r⁻¹)^3 := by
    field_simp
    ring
  rw [eq]
  exact B.toSubring.add_mem (B.toSubring.add_mem (B.toSubring.add_mem
    (B.toSubring.sub_mem (B.toSubring.mul_mem h4 (B.toSubring.pow_mem hi 2)) (B.toSubring.mul_mem h3 (B.toSubring.pow_mem hi 3)))
    (B.toSubring.mul_mem h₄ hi)) (B.toSubring.mul_mem (B.toSubring.add_mem h₆ h₆) (B.toSubring.pow_mem hi 2)))
    (B.toSubring.mul_mem h₈ (B.toSubring.pow_mem hi 3))

#print axioms deuring72_change_root

end Q484.Crystal
