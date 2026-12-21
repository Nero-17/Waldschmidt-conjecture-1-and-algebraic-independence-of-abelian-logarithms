import JUAppBudget
import JActualAppUniform
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem actualStationCost29 {ι : Type} (s : Finset ι)
    (x y : ι → ℝ × ℝ) (ℓ : ι → ℝ) (η U w t γ C : ℝ)
    (hU : 1 ≤ U) (hη : ∀ i ∈ s, 2*η ≤ ℓ i)
    (left : ∀ i ∈ s, |(x i).2| ≤ η) (right : ∀ i ∈ s, |(y i).2| ≤ η)
    (step : ∀ i ∈ s, cartesianLength (x i) (y i) ≤ ℓ i)
    (length : ∑ i ∈ s, ℓ i ≤ U)
    (f : ProbeImage) (a excess : ι → ℝ) (price : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (scale : ∀ i ∈ s, a i ≤ f.metric (x i) (y i) +
      f.metric (x i) ((x i).1,0) + f.metric (y i) ((y i).1,0))
    (zero : ∀ i ∈ s, a i = 0 → excess i ≤ 0)
    (positive : ∀ i ∈ s, 0 < a i → excess i ≤
      a i * logb 2 (1 + (2 : ℝ) ^ (-350 * ℓ i * logb 2 U / a i)))
    (price_le : price ≤ w - t*γ/2 + C*U + ∑ i ∈ s, excess i) :
    price ≤ w - t*γ/2 + (C+2)*U := by
  have foot (z : ℝ × ℝ) : f.metric z (z.1,0) ≤ |z.2| := by
    refine (f.short z (z.1,0)).trans ?_
    simp [cartesianLength, Real.sqrt_sq_eq_abs]
  have bound (i : ι) (hi : i ∈ s) : a i ≤ 2 * ℓ i := by
    linarith only [scale i hi, (f.short (x i) (y i)).trans (step i hi),
      (foot (x i)).trans (left i hi), (foot (y i)).trans (right i hi), hη i hi]
  exact Q484.selector_sum_absorb s a ℓ excess hU ha bound length zero positive price_le

#print axioms actualStationCost29
end Q484.Spectral
