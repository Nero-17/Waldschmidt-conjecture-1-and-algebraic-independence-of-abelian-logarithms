import Q484.Rank.BasisDimension
namespace Q484.Rank
open Filter Topology Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
attribute [local instance] AbelianVariety.ambientTopology

theorem actual39_compact (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    {m : ℕ} (x : Fin m → A.points) :
    CompactSpace (A.pointsOver ℚ_[p]) ∧
    CompactSpace (Fin m → A.pointsOver ℚ_[p]) ∧
    IsCompact (closure ((AddSubgroup.closure (Set.range x)).map (A.extend ℚ_[p]) :
      Set (A.pointsOver ℚ_[p]))) := by
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  exact ⟨inferInstance, inferInstance, isClosed_closure.isCompact⟩
end Q484.Rank
