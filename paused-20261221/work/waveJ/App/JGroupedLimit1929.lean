import Q484.Spectral.SampleTraceRound
import JStreamLimit1925
import JStreamRatio1924
import JResumeAppIndicator
import JKDecay

namespace Q484.Spectral
open Filter Real Q484.Crystal.NeroFirstCopy
open scoped Topology Classical
open Q484.Criterion Q484.Unnumbered20 Q484.Tensor
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1400000 in
theorem groupedLimit1929 (n d t : ℕ → ℕ)
    (hd : ∀ᶠ i in atTop, 0 < d i)
    (G : ∀ i, StationStreams (n i) (d i) (t i) → ℝ) (Z : ∀ i, EuclideanSpace ℂ (StationStreams (n i) (d i) (t i)))
    (s : ∀ i, ChainEntries (n i) (d i) (t i) → Finset ℤ) (c : ∀ i, ChainEntries (n i) (d i) (t i) → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a : ℝ)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray ((identityPower (n i) (d i) (t i) ∘ streamEntries (n i) (d i) (t i))) - realToArray (G i) - Z i‖ ≤ δ i)
    (hl : ∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i (streamEntries (n i) (d i) (t i) j),
      (c i (streamEntries (n i) (d i) (t i) j) k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)
    (he : ∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i (streamEntries (n i) (d i) (t i) j), |(c i (streamEntries (n i) (d i) (t i) j) k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (ha : 0 < a) (hD : ∀ᶠ i in atTop, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) atTop (𝓝 0)) :
    let q := fun i => ⌈(b i : ℝ) * D i ^ (a / 2)⌉₊
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    let Y := fun i => originalIndicator (@edgeSupport (n i) (t i)) (edgeAlphabet (d i))
      (siteBasis (n i) (d i) (t i)) (incidentEquiv (n i) (d i) (t i))
    let P := fun i => (groupLegs (n i) (d i) (t i)).symm
    let E := fun i => streamEntries (n i) (d i) (t i)
    let ρ := fun i => log (1 + 3 * (frob (Y i - R i ∘ P i - (G i ∘ (E i).symm) ∘ P i) /
      frob (Y i))) / log 2 + (b i : ℝ) / (b i + (q i : ℝ))
    (∀ᶠ i in atTop, 0 < q i) ∧
    Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i ≤ 2 / 3 := by
  intro q R Y P E ρ
  have eq : ρ = fun i => log (1 + 3 *
      (frob (identityPower (n i) (d i) (t i) ∘ E i - R i ∘ E i - G i) /
        frob (identityPower (n i) (d i) (t i) ∘ E i))) / log 2 +
        (b i : ℝ) / (b i + (q i : ℝ)) := by
    funext i
    exact streamRatio1924 (n i) (d i) (t i) (b i) (q i) (s i) (c i) (G i)
  rw [eq]
  exact streamLimit1925 n d t hd G Z (fun i => s i ∘ E i) (fun i => c i ∘ E i)
    U D δ η b a hu ht hl he hb ha hD hscale

#print axioms groupedLimit1929
end Q484.Spectral
