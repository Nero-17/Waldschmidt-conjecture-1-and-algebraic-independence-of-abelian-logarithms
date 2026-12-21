import JVAppRho

namespace Q484.Crystal.NeroFirstCopy
open Filter Real Q484.Spectral
open scoped Topology

/-- Lines 5213–5215. Only the entropy maximizer is capped. The diameter
charge still uses the strict budget, including on the right of 2/3. -/
theorem entropy_capped_limit25 {ρ w M diam DY L : ℝ} (hr : ρ ≤ 2 / 3)
    (h : ∀ᶠ r in 𝓝[>] ρ, w ≤ M + r * (diam * (log DY / log 2)) +
      L * patternEntropy (min r (2 / 3))) :
    w ≤ M + ρ * (diam * (log DY / log 2)) + L * patternEntropy ρ := by
  have hc : Continuous (fun r : ℝ => M + r * (diam * (log DY / log 2)) +
      L * patternEntropy (min r (2 / 3))) :=
    (continuous_const.add (continuous_id.mul continuous_const)).add
      (continuous_const.mul (patternEntropy_continuous25.comp
        (continuous_id.min continuous_const)))
  have ht : Tendsto (fun r : ℝ => M + r * (diam * (log DY / log 2)) +
      L * patternEntropy (min r (2 / 3))) (𝓝[>] ρ)
      (𝓝 (M + ρ * (diam * (log DY / log 2)) + L * patternEntropy (min ρ (2 / 3)))) :=
    hc.continuousAt.continuousWithinAt
  simpa only [min_eq_left hr] using ge_of_tendsto ht h

theorem entropy_eventual_capped_limit25 {ι : Type*} {l : Filter ι}
    (ρ w M diam DY L : ι → ℝ)
    (h : ∀ᶠ i in l, ρ i ≤ 2 / 3 →
      ∀ᶠ r in 𝓝[>] (ρ i), w i ≤ M i + r * (diam i * (log (DY i) / log 2)) +
        L i * patternEntropy (min r (2 / 3))) :
    ∀ᶠ i in l, ρ i ≤ 2 / 3 →
      w i ≤ M i + ρ i * (diam i * (log (DY i) / log 2)) +
        L i * patternEntropy (ρ i) := by
  filter_upwards [h] with i hi
  exact fun hr => entropy_capped_limit25 hr (hi hr)

end Q484.Crystal.NeroFirstCopy
