import Mathlib

namespace Q484.Height

/-- The adapted logarithm restricts to the identity in the vertical
coordinate and vanishes horizontally on the vector kernel. -/
theorem shiftU2Coordinates {G K : Type*} [AddCommGroup G] [Field K]
    (L : G →+ K × K) (kernel : K →+ G)
    (adapted : ∀ x, L (kernel x) = (0, x)) (R : G) (c u v : K)
    (hR : L R = (u, v)) :
    let S := (2 : ℕ) • R + kernel c
    ((L R).1, (L R).2, (L S).1, (L S).2) = (u, v, 2 * u, 2 * v + c) := by
  dsimp only
  rw [two_nsmul, map_add, map_add, hR, adapted]
  simp [two_mul]

end Q484.Height
