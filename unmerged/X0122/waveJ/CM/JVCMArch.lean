import JTCMModel
open Filter Topology
namespace Q484.JointCrystal
theorem cm_arch_cross_mk (a b c d : ℂ → ℂ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (hb' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), b z ≠ 0)
    (hd' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z / b z = c z / d z)
    (p q : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt (fun z => a z * d z) p 0)
    (hq : HasFPowerSeriesAt (fun z => c z * b z) q 0)
    (u v w t : ℕ → ℂ)
    (hu : ∀ n, p n (fun _ => 1) = ∑ i ∈ Finset.range (n + 1), u i * v (n - i))
    (hw : ∀ n, q n (fun _ => 1) = ∑ i ∈ Finset.range (n + 1), w i * t (n - i)) :
    PowerSeries.mk u * PowerSeries.mk v = PowerSeries.mk w * PowerSeries.mk t := by
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * d z = c z * b z := by
    filter_upwards [hb', hd', he] with z hz hw' eq
    exact (div_eq_div_iff hz hw').mp eq
  have hz : a 0 * d 0 = c 0 * b 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((ha.mul hd).tendsto.mono_left nhdsWithin_le_nhds)
      ((hc.mul hb).tendsto.mono_left nhdsWithin_le_nhds) h
  have eq : ∀ᶠ z in 𝓝 (0 : ℂ), a z * d z = c z * b z := by
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with z hz'
    by_cases h0 : z = 0
    · subst z; exact hz
    · exact hz' h0
  have ep : p = q := hp.eq_formalMultilinearSeries_of_eventually hq eq
  ext n
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, cm_antidiagonal_range]
  rw [← hu n, ← hw n, ep]
end Q484.JointCrystal
