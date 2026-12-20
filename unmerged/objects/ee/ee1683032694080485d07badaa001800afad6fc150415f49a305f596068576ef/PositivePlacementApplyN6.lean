import Q484.Unnumbered.AppBChain
import Q484.Spectral.PositivePlacementData

namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Appendix B, application to the chains. K simultaneously bounds the tree
length, the scaled entry cost and the coefficient of the linear overhead. -/
theorem positive_placement_chain_contradiction {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, PositivePlacementData T)
    (plane : ∃ T : ImageTarget, PositivePlacementData T ∧ ∃ f : ℝ × ℝ → T.Y,
      ∀ u v, T.dist (f u) (f v) = cartesianLength u v)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M L : ℝ) (tree : TreeSpan p Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
        let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K gap : ℝ, 2 ≤ U → L ≤ K →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - gap + K * U → K * U + 3*K < gap → False := by
  obtain ⟨T, ht, f, hf⟩ := plane
  have pos : 0 < T.dist (f (0,0)) (f (1,0)) := by
    rw [hf]
    norm_num [cartesianLength]
  have ord : ∀ R ∈ targets, R.ordinary := fun R hR =>
    (data R hR).ordinary (positivePlacementSystems ht _ _ pos)
  exact uniform_chain_contradiction p hp support A ha hs D read Z G b q hZ hG hq
    targets ord ext terminal M L tree hM bound

end Q484.Unnumbered

#print axioms Q484.Unnumbered.positive_placement_chain_contradiction
