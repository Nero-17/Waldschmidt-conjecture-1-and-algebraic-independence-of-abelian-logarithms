import Q484.Charts25.Character
import Q484.Corpet25.Model
import Q484.Refs25.GeometricAssembly
import Q484.Main.SectionOne
import Q484.HeightFull.ActionCDDivision
import Q484.Refs25.Periods
import Q484.Refs25.Torsion
import Q484.Refs25.Normalization
open NumberField
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial
namespace Q484.Refs25
open Q484.Main Q484.HeightFull
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology


open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Tensor Q484.Spectral Q484.Arch
open CategoryTheory.Limits Q484.Rank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open IsDedekindDomain Module
theorem GeometricSources.toClassicalReferencesCombined (r : GeometricSources) (reduction : corpetReduction)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
    (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
    (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
    Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (K : Type) [Field K] [NumberField K],
  ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
    (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
    (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) :
    ClassicalReferences := by
  refine classicalReferences r.toSources (corpetModel_of_reduction reduction) ?_ ?_
  · intro K _ _ _ A E m u _ i q
    exact Q484.ChartFull.characterSection84_of_cutoff E u i q (cutoff E u i q)
  · intro K _ _
    exact ball K

#print axioms GeometricSources.toClassicalReferencesCombined
end Q484.Refs25




