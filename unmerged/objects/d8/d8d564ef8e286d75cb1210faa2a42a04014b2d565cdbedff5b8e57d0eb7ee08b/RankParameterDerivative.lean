import Q484.Height.BernardiAnalyticBuild
import Q484.HeightDisk.ValueDerivative

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

theorem rankParameterDerivative {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart E P) :
    let a := bernardiAnalyticBuild d
    ∀ᶠ x in 𝓝 0, HasDerivAt a.t (1-E.a₂*(a.t x)^2-2*E.a₄*a.t x*a.w x-3*E.a₆*(a.w x)^2) x := by
  intro a
  have ht : ∀ᶠ x in 𝓝 (0 : ℚ_[p]), SeriesValue x d.t (a.t x) := a.values.mono fun _ h => h.1
  obtain ⟨r,hs⟩ := bernardi_series_at ht
  filter_upwards [a.values, Metric.eball_mem_nhds (0 : ℚ_[p]) hs.r_pos] with x hv hm
  have hx : SeriesValue x d.t (a.t x) := hv.1
  have hw : SeriesValue x d.w (a.w x) := hv.2.1
  have he : SeriesValue x (derivative d.t)
      (1-E.a₂*(a.t x)^2-2*E.a₄*a.t x*a.w x-3*E.a₆*(a.w x)^2) := by
    rw [d.tangent]
    simpa only [map_one,map_neg,map_ofNat,neg_mul,sub_eq_add_neg] using
      (((SeriesValue.const x 1).add ((SeriesValue.const x (-E.a₂)).mul (hx.pow 2))).add
        ((((SeriesValue.const x (-2)).mul (SeriesValue.const x E.a₄)).mul hx).mul hw)).add
        (((SeriesValue.const x (-3)).mul (SeriesValue.const x E.a₆)).mul (hw.pow 2))
  have hd := (hs.analyticAt_of_mem hm).differentiableAt.hasDerivAt
  have ht' := (ContinuousLinearMap.apply ℚ_[p] ℚ_[p] (1 : ℚ_[p])).hasSum (hs.fderiv.hasSum hm)
  have hv' : HasSum (fun n => coeff n (derivative d.t) * x ^ n) (deriv a.t x) := by
    rw [zero_add] at ht'
    apply ht'.congr_fun
    intro n
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, nsmul_eq_mul, coeff_derivative,
      Nat.cast_add_one]
    ring
  rw [he.1.unique hv']
  exact hd

#print axioms rankParameterDerivative
end Q484.Height
