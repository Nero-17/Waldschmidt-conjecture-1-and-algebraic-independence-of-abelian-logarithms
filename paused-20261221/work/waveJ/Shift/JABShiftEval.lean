import JABShiftLocal

namespace Q484.Main
open Finset
open scoped Matrix

theorem shift_matrix_certificate {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (hd : M.det ≠ 0) (x : I → K) (j : I) (hx : x j = 1) :
    ∑ i, M.adjugate i j * M.det⁻¹ * (x ᵥ* M) i = 1 := by
  have h : ((x ᵥ* M) ᵥ* M.adjugate) j = M.det := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
    simp [hx]
  change (∑ i, (x ᵥ* M) i * M.adjugate i j) = M.det at h
  calc
    _ = (∑ i, (x ᵥ* M) i * M.adjugate i j) * M.det⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := by rw [h, mul_inv_cancel₀ hd]

theorem shift_matrix_proximity {K I R : Type} [Field K] [Fintype I] [DecidableEq I]
    (ab : K →*₀ ℝ) (pos : ∀ x, 0 ≤ ab x) (arch : Bool)
    (tri : ∀ x y, ab (x+y) ≤ if arch then ab x + ab y else max (ab x) (ab y))
    (t : Finset R) (row : I → R) (inside : ∀ i, row i ∈ t)
    (M : Matrix I I K) (hd : M.det ≠ 0) (x : I → K) (j : I) (hx : x j = 1)
    (A U : ℝ) (prox : R → ℝ)
    (coef : ∀ i, ab (M.adjugate i j) ≤ Real.exp A)
    (sectionBound : ∀ i, ab ((x ᵥ* M) i) ≤ Real.exp (U - prox (row i))) :
    ∃ k ∈ t, prox k ≤
      (Real.log (if arch then (Fintype.card I : ℝ) else 1) + A) +
      max 0 (Real.log (ab M.det⁻¹)) + U :=
  shift_certificate_proximity ab pos arch tri t row inside (fun i => M.adjugate i j)
    (x ᵥ* M) M.det A U prox (shift_matrix_certificate M hd x j hx) coef sectionBound

end Q484.Main
