import Q484.Height.BernardiActualExp

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

theorem rankSigmaCurv (σ ζ X₀ : ℂ → ℂ) (hs : Differentiable ℂ σ)
    (ds : ∀ z, σ z ≠ 0 → HasDerivAt σ (ζ z * σ z) z)
    (dz : ∀ z, σ z ≠ 0 → HasDerivAt ζ (-X₀ z) z)
    (z : ℂ) (hz : σ z ≠ 0) :
    deriv (deriv σ) z * σ z - (deriv σ z)^2 = -X₀ z * (σ z)^2 := by
  have h : HasDerivAt (deriv σ) (-X₀ z * σ z + ζ z * (ζ z * σ z)) z := by
    apply ((dz z hz).mul (ds z hz)).congr_of_eventuallyEq
    filter_upwards [(hs z).continuousAt.eventually_ne hz] with y hy
    exact (ds y hy).deriv
  rw [h.deriv, (ds z hz).deriv]
  ring

theorem rankAnalyticCurv (W : WeierstrassCurve.Affine ℤ)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (σ ζ X₀ : ℂ → ℂ) (hs : Differentiable ℂ σ)
    (ds : ∀ z, σ z ≠ 0 → HasDerivAt σ (ζ z * σ z) z)
    (dz : ∀ z, σ z ≠ 0 → HasDerivAt ζ (-X₀ z) z)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), σ z ≠ 0)
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), complexChart.t z =
      (X₀ z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ))*complexChart.w z)
    (h0 : complexChart.w 0 = 0) (s0 : σ 0 = 0)
    (hdd : ∀ z, SeriesValue z (derivative (derivative (X*g))) (deriv (deriv σ) z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
      SeriesValue z (derivative (derivative (X*g))) u ∧
      complexChart.w z*(u*σ z-(deriv σ z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(σ z)^2 := by
  rw [eventually_nhdsWithin_iff] at hne hc
  filter_upwards [hne, hc] with z hn ht
  refine ⟨_, hdd z, ?_⟩
  by_cases hz : z = 0
  · simp [hz, h0, s0]
  rw [rankSigmaCurv σ ζ X₀ hs ds dz z (hn hz), ht hz]
  ring

#print axioms rankAnalyticCurv
end Q484.Height
