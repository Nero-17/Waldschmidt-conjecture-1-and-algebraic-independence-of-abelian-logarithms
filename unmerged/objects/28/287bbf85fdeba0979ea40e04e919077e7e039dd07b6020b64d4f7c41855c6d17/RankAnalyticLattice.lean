import Q484.HeightFull.RankAnalyticSigma
import Q484.HeightFull.VectorSigmaOdd

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed Q484.HeightFull

theorem rankAnalyticLattice (W : WeierstrassCurve.Affine ℤ)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    {σ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods σ periods quasi) (L : PeriodPair)
    (odd : ∀ z, σ (-z) = -σ z)
    (zeros : ∀ z, σ z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ a, periods a = z)
    (dz : ∀ z, σ z ≠ 0 → HasDerivAt (fun w => deriv σ w / σ w) (-L.weierstrassP z) z)
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), complexChart.t z =
      (L.weierstrassP z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ))*complexChart.w z) :
    ∃ g : PowerSeries ℂ, constantCoeff g = 1 ∧ constantCoeff (derivative g) = 0 ∧
      (∀ z, SeriesValue z (X*g) (σ z)) ∧
      (∀ z, SeriesValue z (derivative (X*g)) (deriv σ z)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
        SeriesValue z (derivative (derivative (X*g))) u ∧
        complexChart.w z*(u*σ z-(deriv σ z)^2) =
          -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(σ z)^2) ∧
      ∀ z v q, BernardiEntireIdentity σ (deriv σ) z v q := by
  obtain ⟨A,d⟩ := vectorSigmaClassical h L odd zeros lat
  exact rankAnalyticSigma W complexChart σ (fun w => deriv σ w / σ w) L.weierstrassP A
    h.diff odd h.one (fun z => d.ds z trivial) dz (fun z v => d.diff z trivial v trivial) hc

#print axioms rankAnalyticLattice
end Q484.Height
