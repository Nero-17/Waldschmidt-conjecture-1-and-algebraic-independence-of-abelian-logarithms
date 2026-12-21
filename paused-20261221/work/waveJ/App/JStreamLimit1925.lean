import Q484.Spectral.SampleTraceRound
import JDyadicRatioCeil1915
import JStreamRatio1924
import JResumeAppIndicator
import JKDecay

namespace Q484.Spectral
open Filter Real Q484.Crystal.NeroFirstCopy
open scoped Topology Classical
open Q484.Criterion Q484.Unnumbered20 Q484.Tensor
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1400000 in
theorem streamLimit1925 (n d t : ℕ → ℕ)
    (hd : ∀ᶠ i in atTop, 0 < d i)
    (G : ∀ i, StationStreams (n i) (d i) (t i) → ℝ) (Z : ∀ i, EuclideanSpace ℂ (StationStreams (n i) (d i) (t i)))
    (s : ∀ i, StationStreams (n i) (d i) (t i) → Finset ℤ) (c : ∀ i, StationStreams (n i) (d i) (t i) → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a : ℝ)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray ((identityPower (n i) (d i) (t i) ∘ streamEntries (n i) (d i) (t i))) - realToArray (G i) - Z i‖ ≤ δ i)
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
    let ρ := fun i => log (1 + 3 * (frob ((identityPower (n i) (d i) (t i) ∘ streamEntries (n i) (d i) (t i)) - R i - G i) / frob ((identityPower (n i) (d i) (t i) ∘ streamEntries (n i) (d i) (t i))))) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    (∀ᶠ i in atTop, 0 < q i) ∧
    Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i ≤ 2 / 3 := by
  refine dyadicRatioCeil1915 (fun i => StationStreams (n i) (d i) (t i))
    (fun i => identityPower (n i) (d i) (t i) ∘ streamEntries (n i) (d i) (t i))
    G Z s c U D δ η b a hu ht hl he ?_ hb ha hD hscale
  filter_upwards [hd] with i hi
  have hc : ∀ e : SharedEdge (n i) (t i), 0 < Fintype.card (edgeAlphabet (d i) e) := by
    rintro ⟨k, _ | j⟩
    · exact Fintype.card_pos_iff.mpr ⟨(⟨0, hi⟩ : Fin (d i))⟩
    · exact Fintype.card_pos_iff.mpr ⟨(0 : Fin 2)⟩
  have h : 1 ≤ frob (originalIndicator (@edgeSupport (n i) (t i)) (edgeAlphabet (d i))
      (siteBasis (n i) (d i) (t i)) (incidentEquiv (n i) (d i) (t i))) := by
    unfold frob
    convert (sharedIndicatorNorm _ _ hc _ (incidentEquiv (n i) (d i) (t i))).2.2 using 1 <;>
      congr! <;> first | rfl | apply Subsingleton.elim
  rw [original_shared_identity, frob_relabel] at h
  rw [frob_relabel]
  exact h

#print axioms streamLimit1925
end Q484.Spectral
