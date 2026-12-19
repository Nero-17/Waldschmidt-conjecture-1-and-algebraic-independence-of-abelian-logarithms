import Q484.HeightFull.RankAnalyticAddition
import Q484.HeightFull.RankAnalyticEntire
import Q484.HeightFull.RankAnalyticCurv
import Q484.HeightFull.RankSigmaPunctured

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

/-- The analytic input to the formal transport uses the unmodified sigma function. -/
theorem rankAnalyticSigma (W : WeierstrassCurve.Affine ℤ)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (σ ζ X₀ A : ℂ → ℂ) (hs : Differentiable ℂ σ)
    (odd : ∀ z, σ (-z) = -σ z) (unit : deriv σ 0 = 1)
    (ds : ∀ z, σ z ≠ 0 → HasDerivAt σ (ζ z * σ z) z)
    (dz : ∀ z, σ z ≠ 0 → HasDerivAt ζ (-X₀ z) z)
    (diff : ∀ z v, σ (z+v)*σ (z-v) = σ z^2*A v - A z*σ v^2)
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), complexChart.t z =
      (X₀ z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ))*complexChart.w z) :
    ∃ g : PowerSeries ℂ, constantCoeff g = 1 ∧ constantCoeff (derivative g) = 0 ∧
      (∀ z, SeriesValue z (X*g) (σ z)) ∧
      (∀ z, SeriesValue z (derivative (X*g)) (deriv σ z)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
        SeriesValue z (derivative (derivative (X*g))) u ∧
        complexChart.w z*(u*σ z-(deriv σ z)^2) =
          -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(σ z)^2) ∧
      ∀ z v q, BernardiEntireIdentity σ (deriv σ) z v q := by
  obtain ⟨s0,hne⟩ := rankSigmaPunctured σ hs odd unit
  obtain ⟨g,cg,dg,hf,hd,hdd⟩ := rank_analytic_entire σ hs odd unit
  exact ⟨g,cg,dg,hf,hd,rankAnalyticCurv W complexChart g σ ζ X₀ hs ds dz hne hc
    complexChart.zero_w s0 hdd,rankAnalyticAddition σ A hs odd unit diff⟩

#print axioms rankAnalyticSigma
end Q484.Height
