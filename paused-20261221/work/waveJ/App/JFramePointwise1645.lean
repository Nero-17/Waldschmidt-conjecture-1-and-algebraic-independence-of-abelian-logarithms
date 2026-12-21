import JActualAppExecution

namespace Q484.Unnumbered
open Real Filter Asymptotics

theorem frameFromPointwiseSelector (h E : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (r : ℕ → ℝ) (hr : r =o[atTop] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in atTop, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ) (hK : 0 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (flat : Set RealSpectrumN6) (hflat : flat.Nonempty)
    (U : ℕ → Type) [∀ i, Nonempty (U i)]
    (Z A F : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in atTop, ∀ w : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i w - A i w = C + G + L ∧
      (∀ a b, ∃ j : ℕ, (j : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) ∧
        ∃ t : ℤ, (2:ℝ)^j * C a b = t) ∧
      (∀ a b, ∃ t : ℤ, G a b = (2:ℝ)^(100*E i) * t) ∧
      (∀ a b, |L a b| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : ↥flat =>
        2 * (log (q.val.value C) / log 2))) ≤ 2 * (E i : ℝ) - δ * E i / 2))

    (selection : ∀ᶠ i in atTop, ∃ u : U i, Z i u = 1 + F i u ∧
      ∀ a b, ∃ t : ℤ,
        |F i u a b - A i u a b - (2:ℝ)^(20*E i) * t| ≤ 1/(2:ℝ)^(19*E i)) : False := by
  classical
  let good := fun i (w : U i) => Z i w = 1 + F i w ∧
    ∀ a b, ∃ t : ℤ,
      |F i w a b - A i w a b - (2:ℝ)^(20*E i) * t| ≤ 1/(2:ℝ)^(19*E i)
  let u := fun i => Classical.epsilon (good i)
  have joint : ∀ᶠ i in atTop, good i (u i) := by
    filter_upwards [selection] with i hi
    exact Classical.epsilon_spec hi
  exact originalFrameExecution h E hh r hr he k K hK hd flat hflat U u Z A F first
    (joint.mono fun _ hw => hw.2) (joint.mono fun _ hw => hw.1)

#print axioms frameFromPointwiseSelector
end Q484.Unnumbered
