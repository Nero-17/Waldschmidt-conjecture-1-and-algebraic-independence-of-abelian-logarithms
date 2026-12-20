import Q484.Unnumbered.AppBExec00Price

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

theorem u31_no_saving {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in l, ¬ ∃ C : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∀ u v, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C u v = a) ∧
      (∀ u v, ∃ a : ℤ,
        |(1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) u v - C u v -
          (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(18*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E i : ℝ) - δ * E i / 2) := by
  by_contra hf
  exact appBExec00Price h E B hh r hr he k K hb hd hf

#print axioms u31_no_saving
end Q484.Unnumbered
