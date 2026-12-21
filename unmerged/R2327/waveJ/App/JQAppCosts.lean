import JQAppEntropy

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Real

/-- Appendix B, lines 5226–5235. The actual pattern entropy and original
parenthesization agree with uniform_from_ATG25. -/
theorem rounded_chain_cost_contradiction25 {U w M t γ ρ diam logD L c A C : ℝ}
    (hc : 0 < c) (hu : 1 ≤ U)
    (large : 2 * (A + C * (log 3 / log 2) + 1) / c < U)
    (saving : c * U ^ 60 ≤ t * γ) (chain : M ≤ w - t * γ / 2 + A * U)
    (diameter : ρ * (diam * logD) ≤ 1)
    (hL : 0 ≤ L) (cost : L ≤ C * U) (hr : 0 ≤ ρ) (hs : ρ ≤ 2 / 3)
    (comparison : w ≤ M + ρ * (diam * logD) + L * patternEntropy ρ) : False := by
  have loss := chain_tree_entropy_budget L U C ρ hL cost hr hs
  have sq : U ^ 2 ≤ U ^ 60 := pow_le_pow_right₀ hu (by decide)
  have strict := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp large) (show 0 < U by linarith)
  have bound := (mul_le_mul_of_nonneg_left sq hc.le).trans saving
  linarith only [hu, strict, bound, chain, diameter, loss, comparison]

end Q484.Crystal.NeroFirstCopy
