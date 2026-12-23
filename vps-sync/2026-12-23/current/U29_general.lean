import N50

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset
open scoped Classical

/-- Appendix B, general estimate. The dimension counts every entry of the
original product, including zeros. The three ATG inputs are explicit. -/
theorem u29_general (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G E : (∀ i, D i) → ℝ) (split : originalIndicator support A D read = Z + G + E)
    (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (j : S ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p D (fun i => (Z i : ℂ)) M) :
    let Y := originalIndicator support A D read
    let ε := frob E / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ a, (log (Fintype.card (A a)) / log 2) * Q484.Tensor.δ (p '' support a)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * ((-((1-ρ)*log (1-ρ)) - ρ*log ρ) / log 2 + ρ) := by
  intro Y ε ρ hρ
  exact n50 extension comparison boundary p hp support A ha hs D read Z G E split
    b q hq hZ hG j x hj tree hM hz hρ

#print axioms u29_general
end Q484.Spectral
