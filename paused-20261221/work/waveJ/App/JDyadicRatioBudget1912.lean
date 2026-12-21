import Q484.Spectral.SampleTraceRound
import JDyadicRatioLimit1906
import JKDecay

namespace Q484.Spectral
open Filter Real Q484.Crystal.NeroFirstCopy
open scoped Topology

set_option maxHeartbeats 1400000 in
theorem dyadicRatioBudget1912 (κ : ℕ → Type) [∀ i, Fintype (κ i)]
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
    (hq : ∀ᶠ i in atTop, (b i : ℝ) * D i ^ (a / 2) ≤ (q i : ℝ))
    (ha : 0 < a) (hD : ∀ᶠ i in atTop, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) atTop (𝓝 0)) :
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    let ρ := fun i => log (1 + 3 * (frob (Y i - R i - G i) / frob (Y i))) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i ≤ 2 / 3 := by
  refine dyadicRatioLimit1906 κ Y G Z s c U D δ η b q a hu ht hl he hy ?_ ha hD hscale
  filter_upwards [hq, hD] with i hi hdi
  have hd : 0 < D i := zero_lt_one.trans hdi
  rw [neg_div, Real.rpow_neg hd.le]
  by_cases hz : b i = 0
  · rw [hz, Nat.cast_zero, zero_div]
    positivity
  exact beta_le _ _ _ (by exact_mod_cast Nat.pos_of_ne_zero hz)
    (Real.rpow_pos_of_pos hd _) hi

#print axioms dyadicRatioBudget1912
end Q484.Spectral
