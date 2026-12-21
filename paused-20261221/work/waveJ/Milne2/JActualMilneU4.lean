import SpanRows
open Module Filter
namespace Q484.Unnumbered
theorem actualMilneUniformBudget {η : ℝ} (hη : 0 < η) (b : ℕ) :
    0 < η / 2 ∧ ∀ᶠ D : ℝ in atTop,
    ∀ (a : ℝ) (k : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin b)))
      (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] (index : ℕ),
      ((∃ v : Basis (Fin (finrank ℝ W)) ℤ L,
        D ^ (η + 2*a*k*finrank ℝ W) * basisCost W.subtypeₗᵢ v ≤ (index : ℝ)) →
        D ^ (η / 2 + 2*a*k*finrank ℝ W) * ZLattice.covolume L ≤ (index : ℝ)) ∧
      (D ^ (η + 2*a*k*finrank ℝ W) * ZLattice.covolume L ≤ (index : ℝ) →
        ∃ v : Basis (Fin (finrank ℝ W)) ℤ L,
          D ^ (η / 2 + 2*a*k*finrank ℝ W) * basisCost W.subtypeₗᵢ v ≤ (index : ℝ)) := by
  obtain ⟨hp, hu⟩ := intrinsic_budget hη b
  refine ⟨hp, ?_⟩
  filter_upwards [hu] with D hD
  intro a k W L _ _ index
  exact hD L W.subtypeₗᵢ (2*a*k*finrank ℝ W) index
end Q484.Unnumbered
