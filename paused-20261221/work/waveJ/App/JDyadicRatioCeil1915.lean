import Q484.Spectral.SampleTraceRound
import JDyadicRatioBudget1912
import JKDecay

namespace Q484.Spectral
open Filter Real Q484.Crystal.NeroFirstCopy
open scoped Topology

set_option maxHeartbeats 1400000 in
theorem dyadicRatioCeil1915 (κ : ℕ → Type) [∀ i, Fintype (κ i)]
    (Y G : ∀ i, κ i → ℝ) (Z : ∀ i, EuclideanSpace ℂ (κ i))
    (s : ∀ i, κ i → Finset ℤ) (c : ∀ i, κ i → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a : ℝ)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray (Y i) - realToArray (G i) - Z i‖ ≤ δ i)
    (hl : ∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i j,
      (c i j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)
    (he : ∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i j, |(c i j k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hy : ∀ᶠ i in atTop, 1 ≤ frob (Y i))
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (ha : 0 < a) (hD : ∀ᶠ i in atTop, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) atTop (𝓝 0)) :
    let q := fun i => ⌈(b i : ℝ) * D i ^ (a / 2)⌉₊
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    let ρ := fun i => log (1 + 3 * (frob (Y i - R i - G i) / frob (Y i))) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    (∀ᶠ i in atTop, 0 < q i) ∧
    Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i ≤ 2 / 3 := by
  intro q R ρ
  have hq (i : ℕ) : (b i : ℝ) * D i ^ (a / 2) ≤ (q i : ℝ) :=
    Nat.le_ceil _
  refine ⟨?_, dyadicRatioBudget1912 κ Y G Z s c U D δ η b q a hu ht hl he hy
    (Eventually.of_forall hq) ha hD hscale⟩
  filter_upwards [hb, hD] with i hi hdi
  have hd : 0 < D i := zero_lt_one.trans hdi
  have hp : 0 < (q i : ℝ) := lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr hi) (Real.rpow_pos_of_pos hd _)) (hq i)
  exact Nat.cast_pos.mp hp

#print axioms dyadicRatioCeil1915
end Q484.Spectral
