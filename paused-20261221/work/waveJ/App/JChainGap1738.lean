import JChainExclusion1730
namespace Q484.Spectral
open Filter Topology

theorem chainGap1738 (U t γ : ℕ → ℝ) (C c : ℝ) (hc : 0 < c)
    (hu : Tendsto U atTop atTop)
    (lower : ∀ᶠ i in atTop, c * U i ^ 60 ≤ t i * γ i) :
    Tendsto (fun i => t i * γ i / 2 - (C + 2) * U i) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hu.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop ((2 * (C+3)) / c)), lower, hu.eventually (eventually_ge_atTop b)] with i hi hlarge hl hb
  have h := (div_le_iff₀ hc).mp hlarge
  have hpow : U i ^ 2 ≤ U i ^ 60 := pow_le_pow_right₀ hi (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right h (zero_le_one.trans hi)
  linarith only [hmul, mul_le_mul_of_nonneg_left hpow hc.le, hl, hb]

#print axioms chainGap1738
end Q484.Spectral

