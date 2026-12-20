import Mathlib

namespace Q484.CrystalFull

/-- The three matrices represent the sections Z, X+aZ and Y+bZ.
Both local bases may change, even over a ring with zero divisors. -/
theorem descend72NormFrameN7 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (L P : (Matrix n n R)ˣ) (Z X Y : Matrix n n R) :
    let S : Fin 3 → Matrix n n R := ![Z, X, Y]
    let before := fun i => (S i).det
    let after := fun i => ((L : Matrix n n R) * S i * (P : Matrix n n R)).det
    ∃ u : Rˣ, (∀ i, after i = (u : R) * before i) ∧
      ∀ i j, after i * before j = before i * after j := by
  intro S before after
  let d : (Matrix n n R)ˣ → Rˣ := fun A =>
    ⟨(A : Matrix n n R).det, (↑(A⁻¹) : Matrix n n R).det,
      by rw [← Matrix.det_mul]; simp,
      by rw [← Matrix.det_mul]; simp⟩
  have scale (i : Fin 3) : after i = (↑(d L * d P) : R) * before i := by
    change ((L : Matrix n n R) * S i * (P : Matrix n n R)).det =
      ((L : Matrix n n R).det * (P : Matrix n n R).det) * (S i).det
    rw [Matrix.det_mul, Matrix.det_mul]
    ring
  refine ⟨d L * d P, scale, ?_⟩
  intro i j
  rw [scale i, scale j]
  ring

#print axioms descend72NormFrameN7
end Q484.CrystalFull

