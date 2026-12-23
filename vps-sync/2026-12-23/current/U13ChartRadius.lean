import Q484.HeightComplex.RankChiShort
namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
set_option maxHeartbeats 1400000
theorem u13ChartRadius (W : WeierstrassCurve.Affine ℤ) :
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R),
    ∀ p : ℕ, ∀ [Fact p.Prime],
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p]) R
      let D := bernardiChartMap (algebraMap ℚ ℚ_[p]) d
      let c := (W.b₂ : ℚ_[p])/12
      let short := R₀ + C c
      ∃ r : ℝ, 0 < r ∧ ∀ z : ℚ_[p], ‖z‖ < r → z ≠ 0 →
        bernardiSum R₀ z ≠ 0 ∧
        (∀ A, D.atPoint z A → SeriesValue z (1 + X^2*R₀) (z^2*sigmaPointX A)) ∧
        bernardiSum short z ≠ 0 ∧ NormedSpace.exp (c*z^2/2) ≠ 0 ∧
        bernardiSum R₀ z = bernardiSum short z * NormedSpace.exp (c*z^2/2) ∧
        cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) R₀ z =
          (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * z^n) / bernardiSum short z := by
  obtain ⟨R,⟨d⟩⟩ := bernardi_chart_exists W
  refine ⟨R,d,?_⟩
  intro p inst R₀ D c short
  have h1 : ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])).a₁ = 0 := by
    simp [bernardiCurve, WeierstrassCurve.map]
  have h3 : ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])).a₃ = 0 := by
    simp [bernardiCurve, WeierstrassCurve.map]
  have all := (bernardi_disc_values p D h1 h3).and
    ((bernardi_shift_on_disc p D h1 h3 c).and (rankChiShort W p d))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨r,hr,?_⟩
  intro z hz hn
  obtain ⟨h,s,t⟩ := sub (show z ∈ Metric.ball (0 : ℚ_[p]) r by
    simpa only [Metric.mem_ball,dist_zero_right] using hz)
  exact ⟨(h hn).1,(h hn).2.2,(s hn).1,(s hn).2.1,(s hn).2.2,(t hn).2⟩
end Q484.Height
