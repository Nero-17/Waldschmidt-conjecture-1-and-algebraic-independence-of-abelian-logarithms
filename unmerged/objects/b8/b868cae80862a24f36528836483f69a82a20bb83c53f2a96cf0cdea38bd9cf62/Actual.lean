import Q484.Boundary25.Flux
import Q484.Perimeter.UniformSteiner
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Smooth Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem uniform_from_ATG25 {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (source : n7PositiveExtension) (ref : ATG58Boundary71Plane25)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (M L : ℝ) {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  have flux := (firstSpectrumBoundary25 source ref plane).1
  exact uniform_network_steiner p hp support A ha hs D read Z G b q hZ hG hq ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux M L e x he tree hM bound
#print axioms uniform_from_ATG25
end Q484.Crystal.NeroFirstCopy

