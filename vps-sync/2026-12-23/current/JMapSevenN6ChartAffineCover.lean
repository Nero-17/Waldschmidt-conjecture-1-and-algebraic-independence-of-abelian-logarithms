import JMapSevenN6ChartFixedProjection
open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The same embedding realizes h by coordinate i and each remaining
section by a degree-one form. The preimage identities come from the linear system. -/
theorem n6_chart_affine_cover {K I : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K))) [IsProper X.hom]
    (π : X.left ⟶ space (Option (Fin g)) K)
    (hπ : π ≫ projection (Option (Fin g)) K = X.hom)
    (e : X.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (s : Fin g → MvPolynomial I K) (degree : ∀ j, s j ∈ grading I K 1)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (rest : ∀ j, π ⁻¹ᵁ U K (some j) =
      e ⁻¹ᵁ Proj.basicOpen (grading I K) (s j)) :
    (∀ j, IsAffineOpen (π ⁻¹ᵁ U K j)) ∧ IsFinite π ∧
      IsAffineOpen (e ⁻¹ᵁ U K i) ∧ (π.app (U K none)).hom.Finite := by
  have aff (j : Option (Fin g)) : IsAffineOpen (π ⁻¹ᵁ U K j) := by
    cases j with
    | none =>
      rw [first]
      exact (affine_U K i).preimage e
    | some k =>
      rw [rest k]
      exact (Proj.isAffineOpen_basicOpen (grading I K) (s k) (degree k) (by decide)).preimage e
  obtain ⟨hf,ha,hr⟩ := n6_fixed_projection_finite X π hπ aff
  rw [first] at ha
  exact ⟨aff,hf,ha,hr⟩
end Q484.Projection
