import JActualAppChainObstruction
import JActualAppStationPath
import JActualAppStationCost

namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem actualStations29 (extension : atg33Placement25) (comparison : atg34Comparison25)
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
    (t γ U C η : ℝ) (hq : 0 < q) (hγ : γ ∈ Set.Icc (0 : ℝ) (1/2))
    (v : ℕ → T) (n : ℕ) (simple : ∀ i j, i < j → j ≤ n → v i ≠ v j)
    (covers : ∀ z, ∃ i ≤ n, v i = z)
    (ℓ : ℕ → ℝ) (hU : 1 ≤ U) (hlarge : 1+2*γ ≤ U)
    (steps : ∀ i ∈ Finset.range n, cartesianLength (y (v i)) (y (v (i+1))) = ℓ i)
    (total : ∑ i ∈ Finset.range n, ℓ i = 1+2*γ)
    (height : ∀ i ≤ n, |(y (v i)).2| ≤ η)
    (separation : ∀ i ∈ Finset.range n, 2*η ≤ ℓ i) :
    let Y := originalIndicator support B D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    let w := ∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)
    let A := siteDiameter p * (log (Fintype.card (∀ j, D j)) / log 2)
    ρ ≤ 2/3 → ρ*A ≤ 1 → 0 ≤ w-t*γ/2+(C+2)*U →
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      ∃ a excess : ℕ → ℝ,
      (∀ i ∈ Finset.range n, 0 ≤ a i) ∧
      (∀ i ∈ Finset.range n, a i ≤ f.metric (y (v i)) (y (v (i+1))) +
        f.metric (y (v i)) ((y (v i)).1,0) +
        f.metric (y (v (i+1))) ((y (v (i+1))).1,0)) ∧
      (∀ i ∈ Finset.range n, a i = 0 → excess i ≤ 0) ∧
      (∀ i ∈ Finset.range n, 0 < a i → excess i ≤
        a i * logb 2 (1 + (2 : ℝ) ^ (-350 * ℓ i * logb 2 U / a i))) ∧
      f.cost S p D (fun z => (Z z : ℂ)) ≤ w-t*γ/2+C*U+∑ i ∈ Finset.range n, excess i) →
    t*γ/2-(C+2)*U ≤ 5 := by
  intro Y ρ w A hρ hA hM localPrice
  have path := actualStationPath29 y v n simple covers
  rw [Finset.sum_congr rfl steps, total] at path
  refine actualChainObstruction29 extension comparison boundary support B hb hs D read
    p hp inc y hy Z G b q hZ hG _ ((C+2)*U) t γ hq hM hγ path ?_ hρ hA le_rfl
  apply (geodesicCostBound_iff extension comparison p D (fun z => (Z z : ℂ)) _).mpr
  intro f hf
  obtain ⟨a,excess,ha,scale,hzero,hpos,hprice⟩ := localPrice f hf
  exact actualStationCost29 (Finset.range n) (fun i => y (v i)) (fun i => y (v (i+1)))
    ℓ η U w t γ C hU separation
    (fun i hi => height i (Nat.le_of_lt (Finset.mem_range.mp hi)))
    (fun i hi => height (i+1) (Finset.mem_range.mp hi))
    (fun i hi => (steps i hi).le) (total.le.trans hlarge) f a excess _
    ha scale hzero hpos hprice

#print axioms actualStations29
end Q484.Spectral
