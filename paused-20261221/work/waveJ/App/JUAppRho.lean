import JTAppRho

namespace Q484.Crystal.NeroFirstCopy
open Filter Real Q484.Spectral
open scoped Topology

/-- Pass from strict error budgets to the endpoint in the rounded comparison. -/
theorem entropy_right_limit25 {ρ w M diam DY L : ℝ}
    (hc : ContinuousAt patternEntropy ρ)
    (h : ∀ᶠ r in 𝓝[>] ρ, w ≤ M + r * (diam * (log DY / log 2)) +
      L * patternEntropy r) :
    w ≤ M + ρ * (diam * (log DY / log 2)) + L * patternEntropy ρ := by
  have ht : ContinuousAt
      (fun r : ℝ => M + r * (diam * (log DY / log 2)) + L * patternEntropy r) ρ :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
      (continuousAt_const.mul hc)
  exact ge_of_tendsto (ht.continuousWithinAt (s := Set.Ioi ρ)) h

theorem entropy_eventual_endpoint25 {ι : Type*} {l : Filter ι}
    (ρ w M diam DY L : ι → ℝ)
    (h : ∀ᶠ i in l, ρ i ≤ 2 / 3 →
      ContinuousAt patternEntropy (ρ i) ∧
      ∀ᶠ r in 𝓝[>] (ρ i), w i ≤ M i + r * (diam i * (log (DY i) / log 2)) +
        L i * patternEntropy r) :
    ∀ᶠ i in l, ρ i ≤ 2 / 3 →
      w i ≤ M i + ρ i * (diam i * (log (DY i) / log 2)) +
        L i * patternEntropy (ρ i) := by
  filter_upwards [h] with i hi
  intro hr
  exact entropy_right_limit25 (hi hr).1 (hi hr).2

end Q484.Crystal.NeroFirstCopy
