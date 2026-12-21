import Mathlib

namespace Q484.End48

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- A norm with restriction composite equal to the fifth power reflects squares. -/
theorem isSquare_of_restrict_fifth (res : G →* H) (norm : H →* G)
    (hcomp : ∀ x, norm (res x) = x ^ 5) {x : G}
    (hx : IsSquare (res x)) : IsSquare x := by
  obtain ⟨y, hy⟩ := hx
  have h : x ^ 5 = norm y * norm y := by
    rw [← hcomp x, hy, map_mul]
  refine ⟨norm y / x ^ 2, ?_⟩
  calc
    x = x ^ 5 / (x ^ 2 * x ^ 2) := by
      rw [← pow_add, show (2 + 2 : ℕ) = 4 by decide, pow_succ' x 4, mul_div_cancel_right]
    _ = norm y / x ^ 2 * (norm y / x ^ 2) := by
      rw [h, div_mul_div_comm]

/-- Equality of square classes of two units can be tested after restriction. -/
theorem restrict_div_isSquare_iff (res : G →* H) (norm : H →* G)
    (hcomp : ∀ x, norm (res x) = x ^ 5) (x y : G) :
    IsSquare (res x / res y) ↔ IsSquare (x / y) := by
  rw [← map_div]
  constructor
  · exact isSquare_of_restrict_fifth res norm hcomp
  · rintro ⟨z, hz⟩
    exact ⟨res z, by rw [hz, map_mul]⟩

end Q484.End48
