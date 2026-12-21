import Q484.Spectral.SampleTraceRound
import JDyadicRatioCeil1915
import JResumeAppIndicator
import JKDecay

namespace Q484.Spectral
open Filter Real Q484.Crystal.NeroFirstCopy
open scoped Topology Classical
open Q484.Tensor

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000 in
theorem dyadicShared1919 (S J : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, Fintype (J i)]
    (support : ∀ i, J i → Set (S i))
    (A : ∀ i, J i → Type) [∀ i j, Fintype (A i j)]
    (haCard : ∀ᶠ i in atTop, ∀ j, 0 < Fintype.card (A i j))
    (B : ∀ i, S i → Type) [∀ i j, Fintype (B i j)]
    (read : ∀ i j, B i j ≃ (∀ k, j ∈ support i k → A i k))
    (G : ∀ i, (∀ j, B i j) → ℝ) (Z : ∀ i, EuclideanSpace ℂ ((∀ j, B i j)))
    (s : ∀ i, (∀ j, B i j) → Finset ℤ) (c : ∀ i, (∀ j, B i j) → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a : ℝ)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray ((originalIndicator (support i) (A i) (B i) (read i))) - realToArray (G i) - Z i‖ ≤ δ i)
    (hl : ∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i j,
      (c i j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)
    (he : ∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i j, |(c i j k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (ha : 0 < a) (hD : ∀ᶠ i in atTop, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) atTop (𝓝 0)) :
    let q := fun i => ⌈(b i : ℝ) * D i ^ (a / 2)⌉₊
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    let ρ := fun i => log (1 + 3 * (frob ((originalIndicator (support i) (A i) (B i) (read i)) - R i - G i) / frob ((originalIndicator (support i) (A i) (B i) (read i))))) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    (∀ᶠ i in atTop, 0 < q i) ∧
    Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i ≤ 2 / 3 := by
  refine dyadicRatioCeil1915 (fun i => ∀ j, B i j)
    (fun i => originalIndicator (support i) (A i) (B i) (read i))
    G Z s c U D δ η b a hu ht hl he ?_ hb ha hD hscale
  filter_upwards [haCard] with i hi
  exact (sharedIndicatorNorm (support i) (A i) hi (B i) (read i)).2.2

#print axioms dyadicShared1919
end Q484.Spectral
