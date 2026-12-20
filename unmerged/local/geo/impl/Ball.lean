import Q484.Refs25.Assemble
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
/-- Fan–Wan, Lemma 5.2, with the chosen complex embeddings. -/
def FanWan52 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
  ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
    (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
    (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w

theorem ball_of_fanWan52 (h : FanWan52) (K : Type) [Field K] [NumberField K] :
    complexBallApproximation K := h K

theorem classicalReferencesOfFanWan52 (r : Sources) (distance : corpetModel)
    (characterBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
    (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
    (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
    Q484.ChartFull.characterSection84 E u i q)
    (h : FanWan52) : ClassicalReferences :=
  classicalReferences r distance characterBound (ball_of_fanWan52 h)
#print axioms classicalReferencesOfFanWan52
end Q484.Refs25
