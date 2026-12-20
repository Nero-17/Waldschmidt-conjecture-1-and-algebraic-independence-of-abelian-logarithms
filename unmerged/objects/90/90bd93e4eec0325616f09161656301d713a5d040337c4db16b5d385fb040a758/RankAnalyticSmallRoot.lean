import Q484.Height.BernardiAnalyticBuild
import Q484.Height.BernardiSmallUnique

namespace Q484.Height
open Filter Topology Q484.Signed

theorem rankAnalyticSmallRoot (p : ℕ) [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart E P)
    (w : ℚ_[p] → ℚ_[p]) (hw : Tendsto w (𝓝 0) (𝓝 0))
    (he : ∀ᶠ t in 𝓝 0, w t = t^3 + E.a₂*t^2*w t + E.a₄*t*w t^2 + E.a₆*w t^3) :
    ∀ᶠ z in 𝓝 0, w ((bernardiAnalyticBuild d).t z) = (bernardiAnalyticBuild d).w z := by
  have ht : Tendsto (bernardiAnalyticBuild d).t (𝓝 0) (𝓝 0) := by
    have h : ∀ᶠ z in 𝓝 (0 : ℚ_[p]), SeriesValue z d.t ((bernardiAnalyticBuild d).t z) :=
      (bernardiAnalyticBuild d).values.mono fun _ hz => hz.1
    have ht := (bernardi_series_at h).analyticAt.continuousAt.tendsto
    rwa [(bernardiAnalyticBuild d).zero_t] at ht
  filter_upwards [ht.eventually he, (bernardiAnalyticBuild d).values,
    bernardi_small_unique E.a₂ E.a₄ E.a₆ ht (hw.comp ht) (bernardiAnalyticBuild_w_tendsto d)]
    with z hz hv hu
  exact hu hz hv.2.2.1

#print axioms rankAnalyticSmallRoot
end Q484.Height
