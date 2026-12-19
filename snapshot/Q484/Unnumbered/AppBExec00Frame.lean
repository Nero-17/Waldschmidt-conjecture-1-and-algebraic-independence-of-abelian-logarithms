import Q484.Unnumbered.AppBExec00Real
import Q484.Unnumbered.AppBExec00Reduce

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

/-- Use the entrywise conclusion of ATG, p. 74, on the original two sites. -/
theorem appBExec00Frame {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (saving : ∃ᶠ i in l, ∃ C : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C u v = a) ∧
      (∀ u v, ∃ a : ℤ,
        |(1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) u v - C u v -
          (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(18*E i)) ∧
      (C ≠ 0 → ∃ q : RealSpectrumN6, 2 * (log (q.value C) / log 2) ≤
        2 * (E i : ℝ) - δ * E i)) : False := by
  obtain ⟨growth, _⟩ := appB_growth h E B hh r hr he k K hb
  apply saving
  filter_upwards [appBExec00Real h E B hh r hr he k K hb hd,
    Q484.Perimeter.growth_dominates h E hh growth,
    hh.eventually (eventually_ge_atTop 1)] with i lower hE hi
  rintro ⟨C,hC,herr,save⟩
  obtain ⟨G,L,eq,hG,hL⟩ := appBExec00Reduce (E := E i) C herr
  have pos := (Q484.Perimeter.determinant_rank (E := E i) rfl
    (hi.trans hE) C G L eq hC hG hL).2.2.2.1
  obtain ⟨q,hq⟩ := save (by intro hc; simp [hc] at pos)
  exact (not_lt_of_ge hq) (lower C G L eq hC hG hL q)

#print axioms appBExec00Frame
end Q484.Unnumbered
