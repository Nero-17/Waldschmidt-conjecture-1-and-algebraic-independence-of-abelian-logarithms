import Q484.Unnumbered.AppBExec00Frame
import Q484.Unnumbered.ATGFirstN6

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

/-- Use the entrywise conclusion of ATG, p. 74, on the original two sites. -/
theorem appBExec00Price {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (saving : ∃ᶠ i in l, ∃ C : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∀ u v, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C u v = a) ∧
      (∀ u v, ∃ a : ℤ,
        |(1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) u v - C u v -
          (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(18*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E i : ℝ) - δ * E i / 2)) : False := by
  apply appBExec00Frame h E B hh r hr he k K hb (half_pos hd)
  apply saving.mono
  rintro i ⟨C,hC,herr,save⟩
  refine ⟨C,?_,herr,fun hn => ⟨rankSpectrumN6,?_⟩⟩
  · intro u v
    obtain ⟨b,hb',a,ha⟩ := hC u v
    refine ⟨(2:ℤ)^(B i - b) * a, ?_⟩
    push_cast
    rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb']
  · rw [div_mul_eq_mul_div]
    refine le_trans (le_csSup ?_ (Set.mem_range_self rankSpectrumN6)) (save hn)
    refine ⟨2 * (log (C.rank : ℝ) / log 2),?_⟩
    rintro _ ⟨q,rfl⟩
    simp only [realSpectrumRankN6,le_refl]

#print axioms appBExec00Price
end Q484.Unnumbered
