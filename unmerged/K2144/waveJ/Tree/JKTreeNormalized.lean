import JTreeScaled
import JTreeInf

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem normalized_inf_JKTree {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    (hne : (joiningLengths25 p).Nonempty)
    
    (C M : ℝ) (hC : 0 < C) (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ C * cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M / C + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        sInf (joiningLengths25 p) * patternEntropy ρ := by
  intro Y ρ hρ
  obtain ⟨L, U, instU, e, x, he, tree⟩ := hne
  letI : Fintype U := instU
  apply joiningLengths25_inf p e x he tree
  rintro l ⟨V, instV, f, y, hy, ht⟩
  letI : Fintype V := instV
  exact normalized_steiner_JTree p hp support A ha hs D read Z G b q hZ hG hq
    extension comparison boundary flat l f y hy ht C M hC hM bound hρ

#print axioms normalized_inf_JKTree
end Q484.Crystal.NeroFirstCopy
