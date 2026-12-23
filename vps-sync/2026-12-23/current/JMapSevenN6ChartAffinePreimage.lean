import Q484.Projection.ProjectiveChart

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem n6_chart_affine_preimage {K I : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K)))
    (π : X.left ⟶ space (Option (Fin g)) K)
    (e : X.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (s : Fin g → MvPolynomial I K) (degree : ∀ j, s j ∈ grading I K 1)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (rest : ∀ j, π ⁻¹ᵁ U K (some j) =
      e ⁻¹ᵁ Proj.basicOpen (grading I K) (s j))
    (j : Option (Fin g)) : IsAffineOpen (π ⁻¹ᵁ U K j) := by
  cases j with
  | none =>
    rw [first]
    exact (affine_U K i).preimage e
  | some k =>
    rw [rest k]
    exact (Proj.isAffineOpen_basicOpen (grading I K) (s k) (degree k) (by decide)).preimage e

end Q484.Projection
