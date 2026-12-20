import Q484.Unnumbered.AppBExec00Price

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

theorem u31_cofinal (h E B : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) (r : ℕ → ℝ)
    (hr : r =o[atTop] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in atTop, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in atTop, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (C : ∀ i, Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (den : ∀ᶠ i in atTop, ∀ u v, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C i u v = a)
    (err : ∀ᶠ i in atTop, ∀ u v, ∃ a : ℤ,
      |(1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) u v - C i u v -
        (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(18*E i))
    (save : ∀ n : ℕ, ∃ i ≥ n, C i ≠ 0 →
      sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value (C i)) / log 2))) ≤
        2 * (E i : ℝ) - δ * E i / 2) : False := by
  apply appBExec00Price h E B hh r hr he k K hb hd
  rw [Filter.frequently_atTop]
  intro n
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (den.and err)
  obtain ⟨i, hi, hs⟩ := save (max n m)
  obtain ⟨hden, herr⟩ := hm i ((le_max_right n m).trans hi)
  exact ⟨i, (le_max_left n m).trans hi, C i, hden, herr, hs⟩

#print axioms u31_cofinal
end Q484.Unnumbered
