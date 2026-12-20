import Q484.HeightFull.N6FluxChain
import Q484.Spectral.InjectivePlacementN6
import Q484.Spectral.Geometry

namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Appendix B, application to the chains. K simultaneously bounds the tree
length, the scaled entry cost and the coefficient of the linear overhead. -/
theorem injective_path_contradictionN6 {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : ∃ T : ImageTarget, InjectivePlacementN6 T ∧ ∃ f : ℝ × ℝ → T.Y,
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
    ∀ U K t γ : ℝ, 2 ≤ U → 16*K ≤ U → L ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - t * γ / 2 + K * U → False := by
  intro Y ρ w U K t γ hu hk hl ht hg hd he hm
  have hu' : 1 ≤ U := by linarith
  have hlarge : U^2 ≤ U^60 := pow_le_pow_right₀ hu' (by decide)
  have hsmall : K*U + 3*K < U^2/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ U by linarith)]
  have pl : ∃ T : ImageTarget, PositivePlacementData T ∧ ∃ f : ℝ × ℝ → T.Y,
      ∀ u v, T.dist (f u) (f v) = cartesianLength u v := by
    obtain ⟨T,h,f,hf⟩ := plane
    exact ⟨T,h.full,f,hf⟩
  exact unit_placement_chain_contradiction p hp support A ha hs D read Z G b q hZ hG hq
    targets (fun T h => (data T h).full) pl cat terminal M L tree hM bound U K (t*γ/2) hu hl hd he hm
    (hsmall.trans_le ((div_le_div_of_nonneg_right hlarge (by norm_num)).trans
      (pathSaving U t γ hu' ht hg)))

#print axioms injective_path_contradictionN6
end Q484.Unnumbered

