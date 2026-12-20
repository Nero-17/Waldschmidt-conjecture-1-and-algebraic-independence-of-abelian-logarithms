import Q484.HeightFull.RankSigmaOffset
namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Filter Topology PowerSeries Q484.Signed

set_option maxHeartbeats 1200000 in
theorem rankAnalyticNormalized (W : WeierstrassCurve.Affine ℤ)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (L : PeriodPair)
    (odd : ∀ z, S (-z) = -S z)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ a, periods a = z)
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), complexChart.t z =
      (L.weierstrassP z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ))*complexChart.w z) :
    ∃ (σ : ℂ → ℂ) (g : PowerSeries ℂ), constantCoeff g = 1 ∧ constantCoeff (derivative g) = 0 ∧
      (∀ z, SeriesValue z (X*g) (σ z)) ∧
      (∀ z, SeriesValue z (derivative (X*g)) (deriv σ z)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
        SeriesValue z (derivative (derivative (X*g))) u ∧
        complexChart.w z*(u*σ z-(deriv σ z)^2) =
          -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(σ z)^2) ∧
      ∀ z v q, BernardiEntireIdentity σ (deriv σ) z v q := by
  obtain ⟨A,d⟩ := vectorSigmaClassical h L odd zeros lat
  obtain ⟨c,hc'⟩ := rankSigmaOffset (X:=L.weierstrassP) (A:=A) h.diff h.zero h.one
    (fun z t => d.diff z trivial t trivial) (fun z => d.coord z trivial)
  refine ⟨rankAnalyticTwist c S,rankAnalyticSigma W complexChart (rankAnalyticTwist c S)
    (fun z => deriv S z / S z + c*z) L.weierstrassP (fun z => A z * Complex.exp (c*z^2))
    (rankAnalyticTwist_differentiable c S h.diff) ?_ ?_ ?_ ?_ ?_ hc⟩
  · intro z
    simp [rankAnalyticTwist,odd]
  · simp [rankAnalyticTwist_deriv _ _ h.diff,h.one]
  · intro z hz
    have hn : S z ≠ 0 := fun he => hz (by simp [rankAnalyticTwist,he])
    convert rankAnalyticTwist_hasDerivAt c S h.diff z using 1
    unfold rankAnalyticTwist
    field_simp
    <;> ring
  · intro z hz
    have hn : S z ≠ 0 := fun he => hz (by simp [rankAnalyticTwist,he])
    simpa only [mul_one,sub_add_cancel,Pi.add_apply] using
      (hc' z hn).add ((hasDerivAt_id' z).const_mul c)
  · intro z v
    have e (x : ℂ) : Complex.exp (c*x^2/2)^2 = Complex.exp (c*x^2) := by
      rw [pow_two,← Complex.exp_add]
      congr 1
      ring
    have t : Complex.exp (c*(z+v)^2/2) * Complex.exp (c*(z-v)^2/2) =
        Complex.exp (c*z^2)*Complex.exp (c*v^2) := by
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 1
      ring
    simp only [rankAnalyticTwist,mul_pow,e]
    rw [mul_mul_mul_comm, d.diff z trivial v trivial,t]
    ring

#print axioms rankAnalyticNormalized
end Q484.Height
