import JActualAppStationWire
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem recovery060_four (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (x y : ℝ × ℝ) (ℓ η : ℝ) (hs : cartesianLength x y ≤ ℓ)
    (hx : |x.2| ≤ η) (hy : |y.2| ≤ η) (hη : 2 * η ≤ ℓ) :
    0 ≤ fourPrice29 f x y ∧
    fourPrice29 f x y ≤ f.metric x y + f.metric x (x.1,0) + f.metric y (y.1,0) ∧
    fourPrice29 f x y ≤ ℓ + 2 * η ∧ fourPrice29 f x y ≤ 2 * ℓ := by
  have h : fourPrice29 f x y ≤ f.metric x y + f.metric x (x.1,0) + f.metric y (y.1,0) :=
    actualFourSiteScale29 f hf ![x,y,(x.1,0),(y.1,0)]
  have foot (z : ℝ × ℝ) : f.metric z (z.1,0) ≤ |z.2| := by
    refine (f.short z (z.1,0)).trans ?_
    simp [cartesianLength, Real.sqrt_sq_eq_abs]
  have hbound : fourPrice29 f x y ≤ ℓ + 2 * η := by
    linarith only [h,(f.short x y).trans hs,(foot x).trans hx,(foot y).trans hy]
  exact ⟨fourPriceNonnegative29 f hf x y,h,hbound,by linarith only [hbound,hη]⟩

end Q484.Spectral
