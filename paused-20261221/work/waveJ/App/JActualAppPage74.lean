import JActualAppFourE
namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral Q484.Perimeter

theorem noSavingOnOriginalFrame {ι : Type*} {l : Filter ι} (h E : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ) (hK : 0 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (flat : Set RealSpectrumN6) (hflat : flat.Nonempty)
    (saving : ∃ᶠ i in l, ∃ C : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,

      (∀ u v, ∃ b : ℕ, (b : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) ∧
        ∃ a : ℤ, (2:ℝ)^b * C u v = a) ∧
      (∀ u v, ∃ a : ℤ, |(1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) u v -
        C u v - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(18*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : ↥flat =>
        2 * (log (q.val.value C) / log 2))) ≤ 2 * (E i : ℝ) - δ * E i / 2)) :
    False := by
  apply noSavingAtFourE h E hh r hr he k K hK (half_pos hd)
  refine saving.mono ?_
  rintro i ⟨C,hC,err,save⟩
  obtain ⟨G,L,eq,hG,hL⟩ := appBExec00Reduce (E := E i) C err
  refine ⟨C,G,L,eq,hC,hG,hL,?_⟩
  intro hn
  rw [div_mul_eq_mul_div]
  have hbound : BddAbove (Set.range (fun q : ↥flat =>
      2 * (log (q.val.value C) / log 2))) := by
    refine ⟨2 * (log (C.rank : ℝ) / log 2),?_⟩
    rintro _ ⟨q,rfl⟩
    simp only [realSpectrumRankN6,le_refl]
  obtain ⟨q,hq⟩ := hflat
  have hle := le_csSup hbound (Set.mem_range_self (⟨q,hq⟩ : ↥flat))
  simpa only [realSpectrumRankN6] using hle.trans (save hn)

#print axioms noSavingOnOriginalFrame
end Q484.Unnumbered
