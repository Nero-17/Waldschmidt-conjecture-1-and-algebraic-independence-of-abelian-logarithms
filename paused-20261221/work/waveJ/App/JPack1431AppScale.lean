import JActualAppNextSelector
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Real

/-- Appendix B, lines 5226–5235. Charge every selector image before
applying the rounded-array comparison at the original placement. -/
theorem common_scale_chain_contradiction25 {ι : Type*} (s : Finset ι)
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
    {K : ℝ} (hK : 0 < K) (hdiam : diam ≤ 2)
    (hlog : 0 ≤ logD) (hsize : logD ≤ K * U ^ 101)
    (hsmall : ρ * U ^ 101 ≤ 1 / (2 * K))
    (hL : 0 ≤ L) (cost : L ≤ C * U) (hr : 0 ≤ ρ) (hs : ρ ≤ 2 / 3)
    (comparison : w ≤ M + ρ * (diam * logD) + L * patternEntropy ρ) : False := by
  have diameter : ρ * (diam * logD) ≤ 1 := by
    calc
      _ ≤ ρ * (2 * logD) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiam hlog) hr
      _ ≤ ρ * (2 * (K * U ^ 101)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by norm_num)) hr
      _ = ρ * U ^ 101 * (2 * K) := by ring
      _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hsmall
  exact three_segment_chain_contradiction25 s a l excess hc hu large saving ha η seg scale
    length hz hp chain diameter hL cost hr hs comparison

end Q484.Crystal.NeroFirstCopy
