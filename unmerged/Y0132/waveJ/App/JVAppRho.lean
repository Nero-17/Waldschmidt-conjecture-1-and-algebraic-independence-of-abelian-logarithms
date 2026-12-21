import JUAppRho

namespace Q484.Crystal.NeroFirstCopy
open Filter Real Q484.Spectral
open scoped Topology

theorem patternEntropy_continuous25 : Continuous patternEntropy := by
  unfold patternEntropy
  fun_prop

/-- At the endpoint the comparison must hold for strict budgets above 2/3 too. -/
theorem entropy_eventual_limit25 {ι : Type*} {l : Filter ι}
    (ρ w M diam DY L : ι → ℝ)
    (h : ∀ᶠ i in l, ρ i ≤ 2 / 3 →
      ∀ᶠ r in 𝓝[>] (ρ i), w i ≤ M i + r * (diam i * (log (DY i) / log 2)) +
        L i * patternEntropy r) :
    ∀ᶠ i in l, ρ i ≤ 2 / 3 →
      w i ≤ M i + ρ i * (diam i * (log (DY i) / log 2)) +
        L i * patternEntropy (ρ i) := by
  apply entropy_eventual_endpoint25
  filter_upwards [h] with i hi
  exact fun hr => ⟨patternEntropy_continuous25.continuousAt, hi hr⟩

end Q484.Crystal.NeroFirstCopy
