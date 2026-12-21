import Q484.OneEquation.OneEquation

namespace Q484.OneEquation
open Filter Q484.Tensor Q484.General Q484.Upper Q484.Readout Q484.Main Q484.Criterion Q484.Spectral Q484.CompareFull Q484.NodeVary Q484.MovingCompare

theorem window_representation_of_uniform_threshold
    {k d : ℕ} {θ : Type} {G : ℕ → Type}
    (P : ℕ → Finset ℕ)
    (L : Matrix (Fin d) (Fin d) (MvPolynomial θ ℤ))
    (ρ : ∀ r, ∀ p : ↥(P r), G r →
      ((Fin k → Fin d) → ZMod p.val) → ((Fin k → Fin d) → ZMod p.val))
    (large : ∀ n : ℕ, ∀ᶠ r in atTop, ∀ p : ↥(P r), n ≤ p.val)
    (image : ∃ n : ℕ, ∀ᶠ r in atTop, ∀ p : ↥(P r), n ≤ p.val →
      ∀ u : θ → ℤ, ((L.map (MvPolynomial.eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : G r) (M : Matrix (Fin d) (Fin d) (ZMod p.val)) (c : ZMod p.val),
          (L.map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (Q484.General.tensorMatrix k M).mulVec v) :
    ∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
      ((L.map (MvPolynomial.eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : G r) (M : Matrix (Fin d) (Fin d) (ZMod p.val)) (c : ZMod p.val),
          (L.map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (Q484.General.tensorMatrix k M).mulVec v := by
  obtain ⟨n, hn⟩ := image
  intro u
  filter_upwards [large n, hn] with r hr him
  exact fun p => him p (hr p) u

end Q484.OneEquation

