import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace
open Finset

/- N6Kodaira: pass n6CreationCurvature Dc Ac G K₀ M ... to the curvature
argument of n6BlockHarmonicJet. The geometric creation and lowering maps
must supply the commutator identity, symmetry and diagonal margin for the
same level M. Density, stable finite blocks, approximation and closed
section identification remain separate obligations at that call. -/
theorem n6CreationCurvature {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E) (G : I → I → ℝ) (c : ℝ) (M : ℕ)
    (creation : ∀ j i x, D j (A i x) = A i (D j x) + G j i • x)
    (symm : ∀ i j, G i j = G j i)
    (margin : ∀ i, c * (M : ℝ) + ∑ j ∈ univ.erase i, |G j i| ≤ G i i)
    (y : I → E) :
    c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ := by
  let B := fun i j => (if i = j then G i i else -|G j i|) * ‖y i‖ ^ 2
  have row (i : I) : c * (M : ℝ) * ‖y i‖ ^ 2 ≤ ∑ j, B i j := by
    have off : ∑ j ∈ univ.erase i, B i j =
        -(∑ j ∈ univ.erase i, |G j i|) * ‖y i‖ ^ 2 := by
      rw [← sum_neg_distrib, sum_mul]
      exact sum_congr rfl fun j hj => by
        simp [B, (mem_erase.mp hj).1.symm]
    rw [← sum_erase_add _ (B i) (mem_univ i), off]
    have diag : B i i = G i i * ‖y i‖ ^ 2 := by simp [B]
    rw [diag, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [margin i]) (sq_nonneg _)
  have pair (i j : I) : B i j + B j i ≤
      2 * ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ := by
    rw [creation, add_sub_cancel_left, real_inner_smul_left]
    by_cases hij : i = j
    · subst j
      simp [B, two_mul]
    have h : |G j i * ⟪y i,y j⟫_ℝ| ≤ |G j i| * (‖y i‖ * ‖y j‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have hji : j ≠ i := fun hji => hij hji.symm
    simp only [B, ite_eq_right hij, ite_eq_right hji, symm i j]
    linarith only [neg_le_of_abs_le h,
      mul_nonneg (abs_nonneg (G j i)) (sq_nonneg (‖y i‖ - ‖y j‖))]
  have lower : c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤ ∑ i, ∑ j, B i j := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => row i
  have both : (∑ i, ∑ j, (B i j + B j i)) ≤
      ∑ i, ∑ j, 2 * ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum] at both
  have swap : (∑ i, ∑ j, B j i) = ∑ i, ∑ j, B i j := sum_comm
  rw [swap] at both
  linarith only [lower, both]

#print axioms n6CreationCurvature
end Q484.PackSeven
