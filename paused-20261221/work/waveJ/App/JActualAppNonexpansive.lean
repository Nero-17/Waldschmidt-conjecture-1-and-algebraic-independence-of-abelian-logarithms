import JActualAppUniform
import JGeodesicBound1625

namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem actualNonexpansive29 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J T : Type} [Fintype S] [Nontrivial S] [Fintype J] [Fintype T]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (inc : S ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
    (Z G : (∀ j, D j) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (M L : ℝ) (hq : 0 < q) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (tree : TreeSpan y Set.univ L)
    (main : geodesicCostBound p D (fun z => (Z z : ℂ)) M) :
    let Y := originalIndicator support B D read
    let ε := frob (Y-Z-G) / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 → (∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ j, D j)) / log 2)) + L * patternEntropy ρ := by
  exact actualUniform29 extension comparison boundary support B hb hs D read p hp inc y hy
    Z G b q hZ hG M L hq hM hL tree
    ((geodesicCostBound_iff extension comparison p D (fun z => (Z z : ℂ)) M).mp main)

#print axioms actualNonexpansive29
end Q484.Spectral
