import Mathlib

namespace Q484.CrystalFull

/-- A splitting of the generic fibre diagonalises the three multiplication
matrices.  Specialisation of the integral determinants uses the same index
set and does not require the special fibre to split. -/
theorem descend72NormSplitN7 {R K k n : Type*} [CommRing R] [Field K] [Field k]
    [Fintype n] [DecidableEq n] (g : R →+* K) (s : R →+* k)
    (M : Fin 3 → Matrix n n R) (P : Matrix n n K) (hp : P.det ≠ 0)
    (v : Fin 3 → n → K)
    (eval : ∀ a i j, ∑ l, P i l * g (M a l j) = v a i * P i j) :
    (∀ a, g (M a).det = ∏ i, v a i) ∧
    (∀ a, s (M a).det = ((M a).map s).det) ∧
    ∀ a, g (M 0).det ≠ 0 → g (M a).det / g (M 0).det = ∏ i, v a i / v 0 i := by
  have h (a : Fin 3) : g (M a).det = ∏ i, v a i := by
    have hm : P * (M a).map g = Matrix.diagonal (v a) * P := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_apply]
      exact eval a i j
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ P.det] at hd
    exact (g.map_det (M a)).trans (mul_left_cancel₀ hp hd)
  refine ⟨h, fun a => s.map_det _, ?_⟩
  intro a _
  rw [h, h, Finset.prod_div_distrib]
#print axioms descend72NormSplitN7
end Q484.CrystalFull
