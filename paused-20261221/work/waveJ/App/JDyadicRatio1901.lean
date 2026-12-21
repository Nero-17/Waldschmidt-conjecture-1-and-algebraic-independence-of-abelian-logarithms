import Q484.Spectral.SampleTraceRound
import JKError

namespace Q484.Spectral
open Filter Real Q484.Crystal.NeroFirstCopy
open scoped Topology

set_option maxHeartbeats 1400000 in
theorem dyadicRatio1901 (κ : ℕ → Type) [∀ i, Fintype (κ i)]
    (Y G : ∀ i, κ i → ℝ) (Z : ∀ i, EuclideanSpace ℂ (κ i))
    (s : ∀ i, κ i → Finset ℤ) (c : ∀ i, κ i → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b q : ℕ → ℕ) (a : ℝ)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray (Y i) - realToArray (G i) - Z i‖ ≤ δ i)
    (hl : ∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i j,
      (c i j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)
    (he : ∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i j, |(c i j k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hy : ∀ᶠ i in atTop, 1 ≤ frob (Y i))
    (hb : ∀ᶠ i in atTop, (b i : ℝ) / (b i + (q i : ℝ)) ≤ D i ^ (-a / 2))
    (hr : Tendsto (fun i => (2 : ℝ) ^ (-(U i ^ 350)) * U i ^ 101) atTop (𝓝 0))
    (hd : Tendsto (fun i => D i ^ (-a / 2) * U i ^ 101) atTop (𝓝 0)) :
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    let ρ := fun i => log (1 + 3 * (frob (Y i - R i - G i) / frob (Y i))) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i ≤ 2 / 3 := by
  intro R ρ
  refine chain_error_from_rounding U D (fun i => frob (Y i - R i - G i))
    (fun i => frob (Y i)) b q a hu ?_ hy hb hr hd
  filter_upwards [ht, hl, he] with i htrace hround hbudget
  exact ⟨Real.sqrt_nonneg _, (complex_to_dyadic_error (Y i) (G i) (Z i)
    (s i) (c i) (b i) (δ i) (η i) htrace hround).trans hbudget⟩

#print axioms dyadicRatio1901
end Q484.Spectral
