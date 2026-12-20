import Q484.HeightFull.RankInvariantLogLaw
import Q484.HeightFull.RankAnalyticSmallRoot

namespace Q484.Height
open Filter Topology Q484.Signed

/-- The local primitive computed in any small branch of the parameter
equation inverts the normalized analytic parametrization. -/
theorem rankLocalPrimitive {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]}
    (d : SigmaFormalChart E P) (L : ℚ_[p] → ℚ_[p]) (hl : AnalyticAt ℚ_[p] L 0)
    (hz : L 0 = 0) (w : ℚ_[p] → ℚ_[p]) (hw : Tendsto w (𝓝 0) (𝓝 0))
    (he : ∀ᶠ t in 𝓝 0, w t = t^3 + E.a₂*t^2*w t + E.a₄*t*w t^2 + E.a₆*w t^3)
    (hd : ∀ᶠ t in 𝓝 0, deriv L t * (1-E.a₂*t^2-2*E.a₄*t*w t-3*E.a₆*(w t)^2) = 1) :
    ∀ᶠ z in 𝓝 0, L ((bernardiAnalyticBuild d).t z) = z := by
  have ht : Tendsto (bernardiAnalyticBuild d).t (𝓝 0) (𝓝 0) := by
    have h := (d.inverse p).1.continuousAt.tendsto
    rw [(d.inverse p).2.2.1] at h
    exact h
  apply rankInvariantLog d L hl hz
  filter_upwards [ht.eventually hd,rankAnalyticSmallRoot p d w hw he] with x hx hxw
  rw [hxw] at hx
  exact hx

#print axioms rankLocalPrimitive
end Q484.Height
