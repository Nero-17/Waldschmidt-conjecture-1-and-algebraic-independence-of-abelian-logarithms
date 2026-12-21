import JVAppBudget
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Real

/-- Appendix B, lines 5226–5235. Charge every selector image before
applying the rounded-array comparison at the original placement. -/
theorem three_segment_chain_contradiction25 {ι : Type*} (s : Finset ι)
    (a l excess : ι → ℝ) {U w M t γ ρ diam logD L c A C : ℝ}
    (hc : 0 < c) (hu : 1 ≤ U)
    (large : 2 * (A + 2 + C * (log 3 / log 2) + 1) / c < U)
    (saving : c * U ^ 60 ≤ t * γ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (η : ι → ℝ) (seg : ∀ i ∈ s, a i ≤ l i + η i + η i)
    (scale : ∀ i ∈ s, 2 * η i ≤ l i)
    (length : ∑ i ∈ s, l i ≤ U)
    (hz : ∀ i ∈ s, a i = 0 → excess i ≤ 0)
    (hp : ∀ i ∈ s, 0 < a i → excess i ≤
      a i * logb 2 (1 + (2 : ℝ) ^ (-350 * l i * logb 2 U / a i)))
    (chain : M ≤ w - t * γ / 2 + A * U + ∑ i ∈ s, excess i)
    (diameter : ρ * (diam * logD) ≤ 1)
    (hL : 0 ≤ L) (cost : L ≤ C * U) (hr : 0 ≤ ρ) (hs : ρ ≤ 2 / 3)
    (comparison : w ≤ M + ρ * (diam * logD) + L * patternEntropy ρ) : False := by
  have hal : ∀ i ∈ s, a i ≤ 2 * l i := by
    intro i hi
    linarith only [seg i hi, scale i hi]
  exact rounded_chain_selector_contradiction25 s a l excess hc hu large saving ha hal length hz hp
    chain diameter hL cost hr hs comparison

end Q484.Crystal.NeroFirstCopy
