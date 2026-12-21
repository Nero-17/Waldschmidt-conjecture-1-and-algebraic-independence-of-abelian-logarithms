import JFiniteBound1622
import JOrdinaryAppLift
import JScaleTargetActual
import JOrdinaryAppTarget

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real

def geodesicCostBound {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) : Prop :=
  ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
    (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) → T.cost S q D V ≤ M

theorem geodesicCostBound_iff (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) :
    geodesicCostBound p D V M ↔
      ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → f.cost S p D V ≤ M := by
  unfold geodesicCostBound
  rw [geodesicUniformBoundIff extension comparison (fun i j => cartesianLength (p i) (p j)) D V M,
    completeFiniteBound1622]
  constructor
  · exact scaleTargetBound1606 p D V
  · intro h T ht y hy
    simpa only [one_mul] using h T ht 1 zero_lt_one y (by simpa only [one_mul] using hy)

theorem geodesicCostBound.scale (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] {p : S → ℝ × ℝ} {D : S → Type} [∀ i, Fintype (D i)]
    {V : (∀ i, D i) → ℂ} {M c : ℝ} (hc : 0 < c) (h : geodesicCostBound p D V M) :
    geodesicCostBound (fun i => c • p i) D V (c*M) := by
  apply (geodesicUniformBoundIff extension comparison
    (fun i j => cartesianLength (c • p i) (c • p j)) D V (c*M)).mpr
  exact completePositiveScaleActual1606 p D V hc
    ((geodesicUniformBoundIff extension comparison
      (fun i j => cartesianLength (p i) (p j)) D V M).mp h)

#print axioms geodesicCostBound_iff
#print axioms geodesicCostBound.scale
end Q484.Unnumbered20
