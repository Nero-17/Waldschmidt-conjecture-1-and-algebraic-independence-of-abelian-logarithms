import Q484.Projection.VeroneseProper
import Q484.Projection.Finite
import Q484.Projection.ProjectiveChartRatio

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Finiteness for the prescribed projective map after identifying its
standard opens with hyperplane complements in the original embedding. -/
theorem n6_fixed_projection_finite {K : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K))) [IsProper X.hom]
    (π : X.left ⟶ space (Option (Fin g)) K)
    (hπ : π ≫ projection (Option (Fin g)) K = X.hom)
    (aff : ∀ j, IsAffineOpen (π ⁻¹ᵁ U K j)) :
    IsFinite π ∧ IsAffineOpen (π ⁻¹ᵁ U K none) ∧ (π.app (U K none)).hom.Finite := by
  have hp : IsProper (π ≫ projection (Option (Fin g)) K) := by
    rw [hπ]
    infer_instance
  have proper : IsProper π := IsProper.of_comp π (projection (Option (Fin g)) K)
  have affine : IsAffineHom π := by
    apply isAffineHom_of_forall_exists_isAffineOpen π
    intro y
    have hy : y ∈ ⨆ j : Option (Fin g), U K j := by
      rw [ProjectiveChart.cover]
      trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact ⟨U K j,hj,affine_U K j,aff j⟩
  have hf : IsFinite π := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨proper,affine⟩
  exact ⟨hf,finiteAffine π (U K none) (affine_U K none)⟩

theorem n6_fixed_projection_charts {K I : Type} [Field K] {g : ℕ}
    (X : Over (Spec (.of K))) [IsProper X.hom]
    (π : X.left ⟶ space (Option (Fin g)) K)
    (hπ : π ≫ projection (Option (Fin g)) K = X.hom)
    (e : Option (Fin g) → (X.left ⟶ space I K)) [∀ j, IsClosedImmersion (e j)]
    (i : Option (Fin g) → I)
    (charts : ∀ j, π ⁻¹ᵁ U K j = (e j) ⁻¹ᵁ U K (i j)) :
    IsFinite π ∧ π ⁻¹ᵁ U K none = (e none) ⁻¹ᵁ U K (i none) ∧
      (π.app (U K none)).hom.Finite ∧
      ∃ t : Fin g → Γ(X.left, π ⁻¹ᵁ U K none), ∀ j,
        t j = π.app (U K none) (sectionEquiv K none (ratio K none (some j))) := by
  have aff (j : Option (Fin g)) : IsAffineOpen (π ⁻¹ᵁ U K j) := by
    rw [charts j]
    exact (affine_U K (i j)).preimage (e j)
  obtain ⟨hf,_,hr⟩ := n6_fixed_projection_finite X π hπ aff
  exact ⟨hf,charts none,hr,fun j => π.app (U K none)
    (sectionEquiv K none (ratio K none (some j))),fun _ => rfl⟩
end Q484.Projection
