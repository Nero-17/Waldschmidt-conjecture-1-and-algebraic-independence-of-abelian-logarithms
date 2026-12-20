import Q484.Unnumbered20.ScaledRound
import Q484.Spectral.TargetGeometry
namespace Q484.Unnumbered20
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Criterion Q484.Unnumbered Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem positive_normal_cost {S : Type} [Fintype S] [Nontrivial S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (base overhead : ℝ)
    (hM : 0 ≤ base + overhead)
    (models : ∀ f, targetImages targets f → ∀ (Q : OrdinarySystem S) (t : ℝ),
      ProbeNormal f.cost p Q t → 0 < t →
      Nonempty (ModelData (∀ i, D i) Z
        (t * (log (Q.value D (fun i => (Z i : ℂ))) / log 2)) base overhead)) :
    ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ base + overhead := by
  intro T ht a ha y hy
  by_cases hz : (fun i => (Z i : ℂ)) = 0
  · rw [hz, (ord T ht).zero, mul_zero]
    exact hM
  obtain ⟨g,hg,hs⟩ := (ext T ht).extension S p a ha y hy
  obtain ⟨f,hf⟩ := targetPullback T (ord T ht) a ha g hs
  have ok : targetImages targets f := ⟨T,ht,a,g,hf⟩
  obtain ⟨Q,t,normal⟩ := (targetGeometry targets ord).normal f ok S p
  have eq := normal.value D _ hz
  rw [hf.value,hg] at eq
  rw [eq]
  rcases normal.nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact hM
  exact (Classical.choice (models f ok Q t normal hpos)).bound
theorem uniform_normal_path {S J : Type} [Fintype S] [Nontrivial S] [Fintype J]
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
    (models : ∀ f, targetImages targets f → ∀ (Q : OrdinarySystem S) (t : ℝ),
      ProbeNormal f.cost p Q t → 0 < t →
      Nonempty (ModelData (∀ i, D i) Z
        (t * (log (Q.value D (fun i => (Z i : ℂ))) / log 2)) base overhead))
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
    (positive_normal_cost p D Z targets ord ext base overhead hM models)
    U K t γ hu hk hl ht hg hd
    ((mul_le_mul_of_nonneg_right err (pow_nonneg (show 0 ≤ U by linarith) 101)).trans he)
    (add_le_add hbase hover)

#print axioms positive_normal_cost
#print axioms uniform_normal_path
end Q484.Unnumbered20

