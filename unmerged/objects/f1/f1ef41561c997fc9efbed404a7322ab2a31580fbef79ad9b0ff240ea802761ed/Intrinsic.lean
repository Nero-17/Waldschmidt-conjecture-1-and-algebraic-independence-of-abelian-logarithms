import Q484.Unnumbered.Dimensional
import Q484.Unnumbered.ProjectionBasis
import Q484.Unnumbered.ProjectionZ
import Q484.Unnumbered.FiniteBalls
import Q484.Unnumbered.Cost

open Module Filter
namespace Q484.Unnumbered

theorem efficient_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v : Basis (Fin (finrank ℝ E)) ℤ L, ∏ i, ‖(v i : E)‖ ≤
      (2 / Real.sqrt 3) ^ (finrank ℝ E * (finrank ℝ E - 1) / 2) * ZLattice.covolume L := by
  obtain ⟨n, v, u, hv, hs, ho, ht, hb⟩ :=
    Projection.reduced_basis L (lattice_finite_balls L)
  obtain ⟨hn, b, he⟩ := Projection.zbasis L v hv hs
  subst n
  refine ⟨b, ?_⟩
  rw [covolume_orthogonal_product L v u hv hs ho ht]
  simpa only [he] using hb

theorem intrinsic_budget {η : ℝ} (hη : 0 < η) (b : ℕ) :
    0 < η / 2 ∧ ∀ᶠ D : ℝ in atTop,
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
      (a : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b)) (shift index : ℝ),
      ((∃ v : Basis (Fin (finrank ℝ E)) ℤ L, D ^ (η + shift) * basisCost a v ≤ index) →
        D ^ (η / 2 + shift) * ZLattice.covolume L ≤ index) ∧
      (D ^ (η + shift) * ZLattice.covolume L ≤ index →
        ∃ v : Basis (Fin (finrank ℝ E)) ℤ L, D ^ (η / 2 + shift) * basisCost a v ≤ index) := by
  obtain ⟨hp, h⟩ := uniform_budget hη (dimensionalCost b)
  refine ⟨hp, ?_⟩
  filter_upwards [h] with D hD
  intro E _ _ _ _ _ L _ _ a shift index
  have hd : finrank ℝ E ≤ b := by
    simpa using LinearMap.finrank_le_finrank_of_injective (show Function.Injective a.toLinearMap from a.injective)
  have hv : 0 ≤ ZLattice.covolume L := by
    unfold ZLattice.covolume
    positivity
  obtain ⟨hu, hl⟩ := dimensional_bounds hd
  refine hD (fun v : Basis (Fin (finrank ℝ E)) ℤ L => basisCost a v)
    _ shift index hv (basisCost_nonneg a) (fun v =>
      (covolume_le_basisCost a v).trans (mul_le_mul_of_nonneg_right hu (basisCost_nonneg a v))) ?_
  obtain ⟨v, he⟩ := efficient_basis L
  exact ⟨v, (basisCost_le a v).trans (he.trans (mul_le_mul_of_nonneg_right hl hv))⟩

#print axioms efficient_basis
#print axioms intrinsic_budget
end Q484.Unnumbered
