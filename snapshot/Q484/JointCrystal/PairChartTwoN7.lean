import Q484.JointCrystal.PairChartProdN7

namespace Q484.Arch

theorem pairChartTwoN7 (x : Fin 2 → ℂ) (trunc : ℕ → Fin 2 → ℂ)
    (b : Fin 2 → ℝ) (t : Fin 2 → ℕ) (J cutoff : ℕ)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : t 0 + t 1 ≤ J) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, ‖x i‖ ≤ b i / r ^ t i)
    (hy : ∀ i, ‖trunc cutoff i‖ ≤ b i / r ^ t i)
    (hd : ∀ i, ‖x i - trunc cutoff i‖ ≤ ε * (b i / r ^ t i)) :
    ‖x 0 * x 1 - trunc cutoff 0 * trunc cutoff 1‖ ≤
      2 * ε * (b 0 * b 1 / r ^ J) := by
  have hs : ∑ i : Fin 2, t i ≤ J := by simpa only [Fin.sum_univ_two] using ht
  simpa [Fin.prod_univ_two] using
    pairChartTotalN7 Finset.univ x (trunc cutoff) b t J hε hr hr' hs hb hx hy hd

#print axioms pairChartTwoN7
end Q484.Arch
