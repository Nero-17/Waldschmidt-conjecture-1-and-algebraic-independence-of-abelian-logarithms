import Mathlib
namespace Q484.JTNRank
variable {I J : Type*} {r : ℕ}
theorem conj_residual (A : Matrix I J ℂ)
    (B : Matrix I (Fin r) ℂ) (C : Matrix (Fin r) J ℂ)
    (i : I) (j : J) :
    ‖(A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) * C.map (starRingEnd ℂ)) i j‖ =
    ‖(A - B * C) i j‖ := by
  have h : (A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) * C.map (starRingEnd ℂ)) i j =
      star ((A - B * C) i j) := by
    simp [Matrix.mul_apply, star_sum, mul_comm]
  rw [h, norm_star]
theorem conj_residual_frobenius [Fintype I] [Fintype J] (A : Matrix I J ℂ)
    (B : Matrix I (Fin r) ℂ) (C : Matrix (Fin r) J ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖(A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) * C.map (starRingEnd ℂ)) i j‖ ^ 2) =
    Real.sqrt (∑ i, ∑ j, ‖(A - B * C) i j‖ ^ 2) := by
  simp only [conj_residual]
end Q484.JTNRank
