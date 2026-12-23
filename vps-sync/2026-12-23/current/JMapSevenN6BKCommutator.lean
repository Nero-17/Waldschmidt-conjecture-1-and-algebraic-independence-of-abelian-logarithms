import Mathlib

open scoped InnerProductSpace

namespace Q484.Projection

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E)

/-- The alternating part counts each unordered pair twice. -/
private theorem n6BKAlternating (y : I → E) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, ‖D i (y j) - D j (y i)‖ ^ 2) =
      (∑ i, ∑ j, ‖D i (y j)‖ ^ 2) -
      (∑ i, ∑ j, ⟪D i (y j), D j (y i)⟫_ℝ) := by
  have swap : (∑ i, ∑ j, ‖D j (y i)‖ ^ 2) = (∑ i, ∑ j, ‖D i (y j)‖ ^ 2) :=
    Finset.sum_comm
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [swap]
  ring

private theorem n6BKPair
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (y : I → E) (i j : I) :
    ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ =
      ⟪A i (y i), A j (y j)⟫_ℝ - ⟪D i (y j), D j (y i)⟫_ℝ := by
  rw [inner_sub_left]
  exact congrArg₂ (fun a b : ℝ => a - b) (adj j (A i (y i)) (y j))
    ((real_inner_comm (y j) (A i (D j (y i)))).trans (adj i (y j) (D j (y i))).symm)

/-- On the common smooth core, only the formal adjoint relation is needed. -/
theorem n6BKCommutator
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ) (y : I → E) :
    ‖∑ i, A i (y i)‖ ^ 2 +
      (1 / 2 : ℝ) * (∑ i, ∑ j, ‖D i (y j) - D j (y i)‖ ^ 2) =
    (∑ i, ∑ j, ‖D i (y j)‖ ^ 2) +
      (∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ) := by
  have comm : (∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ) =
      ‖∑ i, A i (y i)‖ ^ 2 - (∑ i, ∑ j, ⟪D i (y j), D j (y i)⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, n6BKPair D A adj y, Finset.sum_sub_distrib]
  rw [comm, n6BKAlternating D y]
  ring

/-- Curvature bounded below by cM gives coercivity with the same constant. -/
theorem n6BKCommutator_lower
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ) (y : I → E)
    (c : ℝ) (M : ℕ)
    (curvature : c * M * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ) :
    c * M * (∑ i, ‖y i‖ ^ 2) ≤ ‖∑ i, A i (y i)‖ ^ 2 +
      (1 / 2 : ℝ) * (∑ i, ∑ j, ‖D i (y j) - D j (y i)‖ ^ 2) := by
  rw [n6BKCommutator D A adj y]
  exact curvature.trans (le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))

#print axioms n6BKCommutator
#print axioms n6BKCommutator_lower
end Q484.Projection
