import JVAppMatrix
import JWAppCoeff

namespace Q484.JVAppMatrix
open Polynomial
variable {n : ℕ}

theorem jwMatrixEuclidean (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ)
    {K : ℝ} (h : ∀ i j, ‖A i j‖ ≤ K) :
    ∑ i, ‖(A.mulVec x) i‖ ^ 2 ≤
      ((n : ℝ) * K) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  have row (i : Fin n) :
      ‖(A.mulVec x) i‖ ^ 2 ≤ ((n : ℝ) * K ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
    have ht : ‖(A.mulVec x) i‖ ≤ ∑ j, K * ‖x j‖ := by
      change ‖∑ j, A i j * x j‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => K) (fun j => ‖x j‖))
  calc
    _ ≤ ∑ _i : Fin n, ((n : ℝ) * K ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => row i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem jwInverseEuclidean (z x : Fin n → ℂ) {δ B : ℝ}
    (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i, ‖z i‖ ≤ B) :
    ∑ i, ‖((U (fun k => ∏ j ∈ Finset.univ.erase k,
      (X - C (z j)) * C ((z k - z j)⁻¹))).mulVec x) i‖ ^ 2 ≤
      ((n : ℝ) * (((n - 1).factorial : ℝ) *
        ((1 + B) / δ) ^ (n - 1))) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  apply jwMatrixEuclidean
  intro i r
  unfold U
  rw [norm_mul, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · exact_mod_cast Nat.factorial_le (show r.val ≤ n - 1 by omega)
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      (Q484.jwAppBasisCoeff (s := Finset.univ) (z := z) (B := B) hδ
        (fun k _ j _ => hsep k j) (fun k _ => hz k) (Finset.mem_univ i) r.val)

end Q484.JVAppMatrix
