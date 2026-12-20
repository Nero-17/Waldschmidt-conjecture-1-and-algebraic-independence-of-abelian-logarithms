import Q484.Unnumbered.AppBPath
import Q484.Spectral.Error
import Q484.Spectral.FixedTerminalFlux
import Q484.Criterion.ModelData

namespace Q484.Unnumbered20
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Criterion Q484.Unnumbered Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem scaled_round_cost {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (base overhead : ℝ)
    (models : ∀ f, targetImages targets f →
      Nonempty (ModelData (∀ i, D i) Z (f.cost S p D (fun i => (Z i : ℂ))) base overhead)) :
    ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ base + overhead := by
  intro T ht a ha y hy
  obtain ⟨g,hg,hs⟩ := (ext T ht).extension S p a ha y hy
  obtain ⟨f,hf⟩ := targetPullback T (ord T ht) a ha g hs
  have bound := (Classical.choice (models f ⟨T,ht,a,g,hf⟩)).bound
  rw [hf.value, hg] at bound
  exact bound
theorem uniform_rounded_path {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (base overhead L tol Dhalf : ℝ) (tree : TreeSpan p Set.univ L)
    (hM : 0 ≤ base + overhead)
    (models : ∀ f, targetImages targets f →
      Nonempty (ModelData (∀ i, D i) Z (f.cost S p D (fun i => (Z i : ℂ))) base overhead))
    (hb : 0 < (b : ℝ)) (hD : 0 < Dhalf) (hbq : (b : ℝ) * Dhalf ≤ q) :
    let Y := originalIndicator support A D read

    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K t γ : ℝ, 2 ≤ U → 16*K ≤ U → L ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      frob (Y-Z-G) / frob Y ≤ tol →
      ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1 →
      base ≤ w - t * γ / 2 → overhead ≤ K * U → False := by
  intro Y w U K t γ hu hk hl ht hg hd hr he hbase hover
  have err := add_le_add
    (alpha_le _ _ (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hr)
    (beta_le _ _ _ hb hD hbq)
  exact uniform_path_contradiction p hp support A ha hs D read Z G b q hZ hG hq
    targets ord ext terminal (base + overhead) L tree hM
    (scaled_round_cost p D Z targets ord ext base overhead models)
    U K t γ hu hk hl ht hg hd
    ((mul_le_mul_of_nonneg_right err (pow_nonneg (show 0 ≤ U by linarith) 101)).trans he)
    (add_le_add hbase hover)

#print axioms scaled_round_cost
#print axioms uniform_rounded_path
end Q484.Unnumbered20
