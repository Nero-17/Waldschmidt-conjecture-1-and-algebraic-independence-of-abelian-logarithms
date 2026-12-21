import ScaledActual

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem ordinary_contraction_JTree {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ) (M : ℝ)
    (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M)
    (T : ImageTarget) (hT : T ∈ ordinaryTargets) (a : ℝ) (ha : 0 ≤ a)
    (y : S → T.Y)
    (short : ∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) :
    a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hM
  · exact integrated_ordinary_bound_scaled25 p D Z M bound T hT a h y short

set_option maxHeartbeats 1800000 in
theorem normalized_steiner_JTree {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    (L : ℝ) {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L)
    (C M : ℝ) (hC : 0 < C) (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ C * cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M / C + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  refine uniform_from_frozen_unscaled_ATG25 p hp support A ha hs D read Z G b q
    hZ hG hq extension comparison boundary flat (M / C) L e x he tree
    (div_nonneg hM hC.le) ?_
  intro T hT y short
  rw [le_div_iff₀ hC, mul_comm]
  exact bound _ (integratedPositiveScale_mem25 hT hC) y
    (fun i j => mul_le_mul_of_nonneg_left (short i j) hC.le)

end Q484.Crystal.NeroFirstCopy
