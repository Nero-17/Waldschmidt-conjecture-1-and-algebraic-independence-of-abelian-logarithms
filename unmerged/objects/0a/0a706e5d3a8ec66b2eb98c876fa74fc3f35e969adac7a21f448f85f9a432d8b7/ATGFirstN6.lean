import Q484.Unnumbered.RealSpectrumN6

namespace Q484.Unnumbered
open Real Filter
noncomputable def rankSpectrumN6 : RealSpectrumN6 where
  value C := C.rank
  unit d := by simp
  restrict L C R := by
    exact_mod_cast (Matrix.rank_mul_le_left (L * C) R).trans (Matrix.rank_mul_le_right L C)

theorem realSpectrumRankN6 (q : RealSpectrumN6) {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    q.value C = (C.rank : ℝ) := by
  obtain ⟨U,V,W,R,hU,hW,hR⟩ := Q484.Rank.rankFactor C
  have upper := q.restrict U (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) V
  have lower := q.restrict W C R
  rw [Matrix.mul_one,hU,q.unit] at upper
  rw [hW,hR,q.unit] at lower
  exact le_antisymm upper lower

theorem atgFirstN6 {ι : Type} {l : Filter ι} (E B : ι → ℕ) {δ : ℝ}
    (U : ι → Type*) (Z W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E i : ℝ) - δ * E i / 2)) :
    ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ q : RealSpectrumN6, 2 * (log (q.value C) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2) := by
  apply first.mono
  intro i hi u
  obtain ⟨C,G,L,eq,hC,hG,hL,save⟩ := hi u
  refine ⟨C,G,L,eq,hC,hG,hL,fun hn => ⟨rankSpectrumN6,?_⟩⟩
  refine le_trans (le_csSup ?_ (Set.mem_range_self rankSpectrumN6)) (save hn)
  refine ⟨2 * (log (C.rank : ℝ) / log 2),?_⟩
  rintro _ ⟨q,rfl⟩
  simp only [realSpectrumRankN6,le_refl]

#print axioms atgFirstN6
end Q484.Unnumbered
