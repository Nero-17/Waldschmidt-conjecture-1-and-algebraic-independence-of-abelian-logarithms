import Q484.Height.Sampling

namespace Q484.Height
open Matrix
variable {I J S B : Type*} [AddCommGroup S] [Module ℂ S] [Fintype B] [DecidableEq B]

/-- One basis is fixed before any node-dependent coefficient is supplied. -/
theorem n17_fixed_basis_shear (b : Module.Basis B ℂ (SampleSpace ℂ I J S))
    (row col : J → I) (n : ℂ) (l : I → ℂ × ℂ) (χ : I → ℂ) (g : J → ℂ) :
    let e : SampleSpace ℂ I J S ≃ₗ[ℂ] SampleSpace ℂ I J S :=
      sampleShear row n l (fun j => (l (col j)).1) (χ ∘ col) g
    let M := LinearMap.toMatrix b b e.toLinearMap
    let D := LinearMap.toMatrix b b e.symm.toLinearMap
    M * D = 1 ∧ D * M = 1 ∧ IsUnit M.det ∧
      (∀ u, D *ᵥ b.repr u = b.repr (e.symm u)) ∧
      ∀ u : SampleSpace ℂ I J S, M *ᵥ b.repr u = b.repr
        (u.1, fun i => u.2.1 i - (n * u.1) • l i,
          fun j => u.2.2.1 j - χ (col j) * (u.2.1 (row j)).1 +
            (l (col j)).1 * (u.2.1 (row j)).2 - n * u.1 * g j, u.2.2.2) := by
  intro e M D
  have md : M * D = 1 := by
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => e.apply_symm_apply x
    unfold M D
    rw [← LinearMap.toMatrix_comp, he, LinearMap.toMatrix_id]
  have dm : D * M = 1 := by
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => e.symm_apply_apply x
    unfold M D
    rw [← LinearMap.toMatrix_comp, he, LinearMap.toMatrix_id]
  refine ⟨md, dm, ⟨⟨M.det, D.det, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · rw [← Matrix.det_mul, md, Matrix.det_one]
  · rw [← Matrix.det_mul, dm, Matrix.det_one]
  · intro u
    exact LinearMap.toMatrix_mulVec_repr b b e.symm.toLinearMap u
  · intro u
    exact LinearMap.toMatrix_mulVec_repr b b e.toLinearMap u

#print axioms n17_fixed_basis_shear
end Q484.Height
