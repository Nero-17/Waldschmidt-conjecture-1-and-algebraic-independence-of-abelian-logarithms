import U28_atg
import JScaleTargetNetwork
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem u28_scale (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M c : ℝ} (hc : 0 < c)
    (bound : ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      u28ExtendedCost T q D V ≤ (M : WithBot ℝ)) :
    ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (c • p i) (c • p j)) →
      u28ExtendedCost T q D V ≤ ((c * M : ℝ) : WithBot ℝ) := by
  by_cases hv : V = 0
  · intro T ht g q hq
    simp [u28ExtendedCost,hv]
  have h : geodesicCostBound p D V M := by
    intro T ht g q hq
    simpa only [u28ExtendedCost,if_neg hv,WithBot.coe_le_coe] using bound T ht g q hq
  have hs := geodesicCostBound.scale extension comparison hc h
  intro T ht g q hq
  rw [u28ExtendedCost,if_neg hv,WithBot.coe_le_coe]
  exact hs T ht g q hq

theorem u28_scale_iff (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M c : ℝ} (hc : 0 < c) :
    (∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      u28ExtendedCost T q D V ≤ (M : WithBot ℝ)) ↔
    (∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (c • p i) (c • p j)) →
      u28ExtendedCost T q D V ≤ ((c * M : ℝ) : WithBot ℝ)) := by
  refine ⟨u28_scale extension comparison p D V hc, ?_⟩
  intro h
  simpa only [inv_smul_smul₀ hc.ne', inv_mul_cancel_left₀ hc.ne'] using
    u28_scale extension comparison (fun i => c • p i) D V (M := c * M) (inv_pos.mpr hc) h
end Q484.Unnumbered20
