import JFramePointwise1645

namespace Q484.Unnumbered
open Real Filter Asymptotics

theorem u31_frame (h E : ℕ → ℕ) (hh : Tendsto h atTop atTop)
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

    (selection : ∀ᶠ i in atTop, ∃ u : U i, Z i u = 1 + F i u ∧
      ∀ a b, ∃ t : ℤ,
        |F i u a b - A i u a b - (2:ℝ)^(20*E i) * t| ≤ 1/(2:ℝ)^(19*E i)) : False := by
  have hflat : (Set.range restrictLine).Nonempty := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact ⟨restrictLine t,t,rfl⟩
  exact frameFromPointwiseSelector h E hh r hr he k K hK hd
    (Set.range restrictLine) hflat U Z A F first selection

/- ATG 0a7d702ba75d pp.34 and 74. Here k is the exponent in the
denominator bound E*K*h^k, independent of the geometric dimension one.
The pointwise selection is simultaneous for the same A and the same u.
The external line family, estimates (15.1),(15.2) and growth law
remain explicit. The endpoint dimension is 2^E. -/
end Q484.Unnumbered
