import U31_rank
import U31_spectrum
import U31_growth

namespace Q484.Unnumbered
open Real Filter Asymptotics

theorem u31 (h E : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (r : ℕ → ℝ) (hr : r =o[atTop] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in atTop, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ) (hK : 0 ≤ K) {δ : ℝ} (hd : 0 < δ)
    {T : Type} [Nonempty T] (restrictLine : T → RealSpectrumN6)
    (U : ℕ → Type) [∀ i, Nonempty (U i)]
    (Z A F : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in atTop, ∀ w : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i w - A i w = C + G + L ∧
      (∀ a b, ∃ j : ℕ, (j : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) ∧
        ∃ t : ℤ, (2:ℝ)^j * C a b = t) ∧
      (∀ a b, ∃ t : ℤ, G a b = (2:ℝ)^(100*E i) * t) ∧
      (∀ a b, |L a b| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : ↥(Set.range restrictLine) =>
        2 * (log (q.val.value C) / log 2))) ≤ 2 * (E i : ℝ) - δ * E i / 2))

    (selection : ∃ᶠ i in atTop, ∃ u : U i, Z i u = 1 + F i u ∧
      ∀ a b, ∃ t : ℤ,
        |F i u a b - A i u a b - (2:ℝ)^(20*E i) * t| ≤ 1/(2:ℝ)^(19*E i)) : False := by
  let B : ℕ → ℕ := fun i => ⌊(E i : ℝ) * (K * (h i : ℝ)^k)⌋₊
  have hb : ∀ᶠ i in atTop, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) :=
    Eventually.of_forall fun i => Nat.floor_le (by positivity)
  obtain ⟨_,small⟩ := u31_growth h E B hh r hr he k K hb (half_pos hd) selection
  obtain ⟨i,⟨⟨u,frame,sel⟩,loss⟩,decomp,hexp⟩ :=
    (small.and_eventually (first.and he)).exists
  have hE : 0 < E i := by
    have pos : 0 < (E i : ℝ) := by rw [hexp]; positivity
    exact_mod_cast pos
  obtain ⟨C,G,L,eq,den,hG,hL,save⟩ := decomp u
  obtain ⟨hrank,lower⟩ := u31_rank hE ((E i : ℝ) * (K * (h i : ℝ)^k))
    (Z i u) (A i u) (F i u) C G L frame eq den hG hL sel
  have hn : C ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hrank
    exact (lt_irrefl 0) hrank
  have upper := save hn
  rw [(u31_spectrum restrictLine C).2.2] at upper
  dsimp only [B] at loss
  linarith only [lower,upper,loss]

#print axioms u31
end Q484.Unnumbered
