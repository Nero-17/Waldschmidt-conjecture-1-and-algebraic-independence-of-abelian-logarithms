import Q484.Main.LogarithmsRankFromATG25
import Q484.OneEquation.OrdinaryTargets
import Q484.Perimeter.UniformSteiner

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
noncomputable section

def integratedPositiveScaleTarget25 (T : ImageTarget) (a : ℝ) : ImageTarget where
  Y := T.Y
  dist x y := a * T.dist x y
  cost S _ x D _ V := a * T.cost S x D V

theorem integratedPositiveScale_mem25 {T : ImageTarget} (h : T ∈ ordinaryTargets)
    {a : ℝ} (ha : 0 < a) : integratedPositiveScaleTarget25 T a ∈ ordinaryTargets := by
  obtain ⟨ord,ext⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun x y => mul_nonneg ha.le (ord.nonneg x y)
  · intro x
    exact (congrArg (a * ·) (ord.self x)).trans (mul_zero a)
  · intro S _ x D _
    exact (congrArg (a * ·) (ord.zero S x D)).trans (mul_zero a)
  · intro S _ y D _ V hv
    exact (congrArg (a * ·) (ord.collapse S y D V hv)).trans (mul_zero a)
  · intro S _ x y D _ V hv
    have ht := mul_le_mul_of_nonneg_left (ord.transport S x y D V hv) ha.le
    simpa only [integratedPositiveScaleTarget25, mul_add, Finset.mul_sum, mul_assoc] using ht
  · intro S _ _ x
    obtain ⟨Q,t,ht,hval,hpl⟩ := ord.normal S x
    refine ⟨Q,a*t,mul_nonneg ha.le ht,?_,?_⟩
    · intro D _ V hv
      exact (congrArg (a * ·) (hval D V hv)).trans (mul_assoc a t _).symm
    · intro I _ e D _ V hv
      exact (congrArg (a * ·) (hpl I e D V hv)).trans (mul_assoc a t _).symm
  · intro r x i j hij
    exact congrArg (a * ·) (ord.wire x i j hij)
  · intro S _ x y short
    exact ext.extension S x a ha y short

theorem integrated_ordinary_bound_scaled25 {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ) (M : ℝ)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  intro T hT a ha y short
  exact bound _ (integratedPositiveScale_mem25 hT ha) y short

#print axioms integrated_ordinary_bound_scaled25
end
end Q484.Crystal.NeroFirstCopy

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem uniform_from_frozen_unscaled_ATG25 {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    (M L : ℝ) {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  have flux : fixedTerminalFlux ordinaryTargets := (inputsFromATG25 extension comparison boundary flat).1
  exact uniform_network_steiner p hp support A ha hs D read Z G b q hZ hG hq ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux M L e x he tree hM (integrated_ordinary_bound_scaled25 p D Z M bound)
#print axioms uniform_from_frozen_unscaled_ATG25
end Q484.Crystal.NeroFirstCopy



