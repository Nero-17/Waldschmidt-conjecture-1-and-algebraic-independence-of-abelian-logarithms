import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- N6Kodaira, TeX 854. At the curvature step the adjoint and commutator
identities on the geometric core suffice to eliminate symmetry as an input
when the core has a nonzero vector. -/
theorem n6CreationSymmetricCoefficients [Nontrivial E]
    (D A : I → E →ₗ[ℝ] E) (G : I → I → ℝ)
    (adj : ∀ i x y, ⟪D i x, y⟫_ℝ = ⟪x, A i y⟫_ℝ)
    (comm : ∀ j i x, D j (A i x) = A i (D j x) + G j i • x) :
    ∀ i j, G i j = G j i := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have pair (i j : I) : ⟪A j x, A i x⟫_ℝ =
      ⟪D j x, D i x⟫_ℝ + G i j * ⟪x, x⟫_ℝ := by
    rw [← adj i (A j x) x, comm i j x, inner_add_left, real_inner_smul_left,
      real_inner_comm x (A j (D i x)), ← adj j x (D i x)]
  intro i j
  have h := pair i j
  rw [real_inner_comm (A i x) (A j x), real_inner_comm (D i x) (D j x),
    pair j i] at h
  exact mul_right_cancel₀ (real_inner_self_pos.mpr hx).ne' (add_left_cancel h.symm)

/-- N6Kodaira, before applying the symmetric curvature bound. Supply the
actual D, A, adjoint identity, commutator coefficients and column dominance
from the bundle. This removes both the symmetry input and any need for a
nontrivial core, preserving the original c and M. -/
theorem n6CreationSymmetricReplacement [Fintype I] [DecidableEq I]
    (D A : I → E →ₗ[ℝ] E) (G : I → I → ℝ)
    (adj : ∀ i x y, ⟪D i x, y⟫_ℝ = ⟪x, A i y⟫_ℝ)
    (comm : ∀ j i x, D j (A i x) = A i (D j x) + G j i • x)
    (c : ℝ) (M : ℕ)
    (dom : ∀ i, c * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i) :
    ∃ H : I → I → ℝ, (∀ i j, H i j = H j i) ∧
      (∀ j i x, D j (A i x) = A i (D j x) + H j i • x) ∧
      (∀ i, c * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |H j i| ≤ H i i) := by
  rcases subsingleton_or_nontrivial E with h | h
  · letI : Subsingleton E := h
    let H : I → I → ℝ := fun i j => if i = j then c * (M : ℝ) else 0
    refine ⟨H, ?_, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst j
        rfl
      · simp [H, hij, Ne.symm hij]
    · intro i
      have hz : (∑ j ∈ Finset.univ.erase i, |H j i|) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [H, (Finset.mem_erase.mp hj).1]
      rw [hz, add_zero]
      simp [H]
  · letI : Nontrivial E := h
    exact ⟨G, n6CreationSymmetricCoefficients D A G adj comm, comm, dom⟩

#print axioms n6CreationSymmetricCoefficients
#print axioms n6CreationSymmetricReplacement
end Q484.PackSeven
