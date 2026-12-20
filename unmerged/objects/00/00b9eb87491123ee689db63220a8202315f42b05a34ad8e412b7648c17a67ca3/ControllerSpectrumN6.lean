import Q484.Unnumbered.ControllerOutputN6
import Q484.Perimeter.TwoRank

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Perimeter Q484.Spectral
open scoped Classical

/-- The saving is measured by a two-terminal ordinary evaluation of
the very same compressed matrix. The evaluation can vary with the scale. -/
theorem controller_output_spectrumN6 {ι : Type} {l : Filter ι} [l.NeBot] (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (program : ∀ i, Fin (h i ^ 2) → Bool)
    (P : ∀ i, (Fin (h i ^ 2) → Bool) → ControllerPlan (h i ^ 2) (2^(E i)))
    (W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, let u := program i
      ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∑ s, (P i u).output u s) - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (∃ Q : OrdinarySystem Bool, C ≠ 0 → 2 * (log (Q.value (fun _ => Fin (2^(E i))) (fun x => (C (x false) (x true) : ℂ))) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∀ᶠ i in l, let u := program i
      ∀ x y, ∃ a : ℤ,
      |(∑ v, ∑ q, (P i u).term v q) x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤
        1/(2:ℝ)^(19*E i)) :
    False := by
  refine controller_output_rank h E B hh r hr he k K hb hd program P W ?_ second
  apply first.mono
  rintro i ⟨C,G,L,heq,hC,hG,hL,Q,save⟩
  refine ⟨C,G,L,heq,hC,hG,hL,?_⟩
  intro pos
  have hn : C ≠ 0 := by
    intro hc
    simp [hc] at pos
  simpa only [twoSite_rank] using save hn

#print axioms controller_output_spectrumN6
end Q484.Unnumbered
