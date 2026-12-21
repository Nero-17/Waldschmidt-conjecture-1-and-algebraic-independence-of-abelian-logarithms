import JTHeightCover
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
variable {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}}
    (e d : X ⟶ space (Fin n) K)
    (s : X ⟶ space (Fin n × Fin n) K)
theorem jointPivotPreimage (p : Fin n × Fin n)
    (h : ∀ q x, x ∈ jointPivotOpen e d q →
      (s x ∈ U K p ↔ e x ∈ U K p.1 ∧ d x ∈ U K p.2)) :
    s ⁻¹ᵁ U K p = jointPivotOpen e d p := by
  ext x
  have hx : x ∈ (⨆ q, jointPivotOpen e d q) := by
    rw [jointPivotTop e d]
    exact Set.mem_univ _
  obtain ⟨q, hq⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact h q x hq
end Q484.AddChange
