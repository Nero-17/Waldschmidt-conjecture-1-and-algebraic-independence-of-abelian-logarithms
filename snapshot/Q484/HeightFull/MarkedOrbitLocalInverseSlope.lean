import Q484.Height.BernardiActualLog

namespace Q484.HeightFull
open Filter Topology Q484.Height Q484.Signed

theorem bernardiInverseTSlope (p : ℕ) [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart E P) :
    Tendsto (fun z => bernardiInverseT p d z / z) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨hc,hz,hr,_⟩ := bernardiInverseT_spec p d
  obtain ⟨_,hd,h0,_⟩ := d.inverse p
  have ht : Tendsto (bernardiInverseT p d) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h := hc.tendsto
      rw [hz] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hr, self_mem_nhdsWithin] with z he hn
      change z ≠ 0 at hn
      change bernardiInverseT p d z ≠ 0
      intro h
      exact hn (he.symm.trans ((congrArg d.parameter h).trans h0))
  have hs : Tendsto (fun z => d.parameter z / z) (𝓝[≠] 0) (𝓝 1) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hd).congr'
    filter_upwards with z
    simp only [slope_def_field,h0,sub_zero]
  have hi := (hs.comp ht).inv₀ one_ne_zero
  rw [inv_one] at hi
  apply hi.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds hr] with z he
  change (d.parameter (bernardiInverseT p d z) / bernardiInverseT p d z)⁻¹ = _
  rw [he,inv_div]

theorem markedOrbitLocalInverseSlope (W : WeierstrassCurve.Affine ℤ) (p : ℕ)
    [Fact p.Prime] {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P) :
    Tendsto (fun z => bernardiInverseT p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d) z / z)
      (𝓝[≠] 0) (𝓝 1) :=
  bernardiInverseTSlope p _

#print axioms markedOrbitLocalInverseSlope
end Q484.HeightFull
