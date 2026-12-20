import Q484.Unnumbered.CatPlacementChainN6
import Q484.Spectral.UnitTerminalFlux
namespace Q484.Spectral
open Filter
theorem fixedOfUnitN6 (targets : Set ImageTarget)
    
    (flux : unitTerminalFlux targets) :
    fixedTerminalFlux targets := by
  intro r _ J _ P x origin i δ hδ H hi hv hc N h rate cost C seq
  apply flux P x origin i hδ H hi hv hc N h rate cost C
  obtain ⟨hN,hNt,hrt,hht,he⟩ := seq
  refine ⟨hN,hNt,hrt,hht,?_⟩
  filter_upwards [he] with R hR
  obtain ⟨hr,hcst,hbits,Y,V,hY,hV,hsign,hbij,happrox,hcost⟩ := hR
  refine ⟨hr,hcst,hbits,Y,V,hY,hV,hsign,hbij,happrox,?_⟩
  intro T ht q short
  simpa only [one_mul] using
    (hcost T ht 1 zero_lt_one q (by simpa only [one_mul] using short))

end Q484.Spectral
namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Appendix B, application to the chains. K simultaneously bounds the tree
length, the scaled entry cost and the coefficient of the linear overhead. -/
theorem unit_placement_chain_contradiction {S J : Type} [Fintype S] [Fintype J]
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
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : unitTerminalFlux targets)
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
  exact cat_placement_chain_contradiction p hp support A ha hs D read Z G b q hZ hG hq
    targets data plane cat (fixedOfUnitN6 targets terminal) M L tree hM bound

#print axioms unit_placement_chain_contradiction
end Q484.Unnumbered
