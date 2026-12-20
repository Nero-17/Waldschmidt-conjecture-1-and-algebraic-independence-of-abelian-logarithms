import Q484.Unnumbered.AppBExec00Price

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

/-- ATG pp. 34, 74. The same approximation on the original frame
has a global denominator, two error estimates and a rank saving. -/
theorem executionLine25 (h E B : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) (r : ℕ → ℝ)
    (hr : r =o[atTop] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in atTop, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in atTop, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (C : ∀ i, Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (den : ∀ᶠ i in atTop, ∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C i u v = a)
    (err : ∀ᶠ i in atTop, ∀ u v, ∃ a : ℤ,
        |(1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) u v - C i u v -
          (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(18*E i))
    (save : ∃ᶠ i in atTop, C i ≠ 0 →
        2 * (log ((C i).rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2) :
    False := by
  apply appBExec00Frame h E B hh r hr he k K hb (half_pos hd)
  apply (save.and_eventually (den.and err)).mono
  rintro i ⟨hs,ho,ha⟩
  refine ⟨C i,ho,ha,fun hn => ⟨rankSpectrumN6,?_⟩⟩
  rw [realSpectrumRankN6, div_mul_eq_mul_div]
  exact hs hn

#print axioms executionLine25
end Q484.Unnumbered
