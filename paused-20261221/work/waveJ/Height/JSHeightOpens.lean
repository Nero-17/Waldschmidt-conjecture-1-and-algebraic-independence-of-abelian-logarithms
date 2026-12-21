import Q484.HeightGeometricSymmetric
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Height.SegreChart
variable {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}}
-- Q484 840, 918. The cover is valid at all scheme points.
theorem pairedChartCover (f g : X ⟶ space (Fin n) K) :
    (⨆ p : Fin n × Fin n, (f ⁻¹ᵁ U K p.1) ⊓ (g ⁻¹ᵁ U K p.2)) = ⊤ := by
  apply top_unique
  intro x _
  have hf : f x ∈ (⨆ i : Fin n, U K i) := by
    rw [Q484.Projection.ProjectiveChart.cover (Fin n) K]
    exact Set.mem_univ _
  have hg : g x ∈ (⨆ j : Fin n, U K j) := by
    rw [Q484.Projection.ProjectiveChart.cover (Fin n) K]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hf
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hg
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i,j), hi, hj⟩
end Q484.Height.SegreChart
