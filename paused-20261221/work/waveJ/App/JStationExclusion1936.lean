import JGroupedExclusion1931
import JStationSaving1935
import JChainApplication1745
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Criterion Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem stationExclusion1936 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (cap A B : ℝ)
    (n d t : ℕ → ℕ)
    (hd : ∀ᶠ i in atTop, 0 < d i)
    (G : ∀ i, StationStreams (n i) (d i) (t i) → ℝ) (Z : ∀ i, EuclideanSpace ℂ (StationStreams (n i) (d i) (t i)))
    (s : ∀ i, ChainEntries (n i) (d i) (t i) → Finset ℤ) (c : ∀ i, ChainEntries (n i) (d i) (t i) → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a : ℝ)
    (htimes : ∀ᶠ i in atTop, (t i : ℝ) = U i ^ 100)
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
    ∀ᶠ i in atTop, ∀ {T : Type} [Fintype T] [Nontrivial (ChainSites (n i))]
      (p : ChainSites (n i) → ℝ × ℝ) (hp : Function.Injective p)
      (inc : ChainSites (n i) ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
      (hG : ∀ z, ∃ k : ℤ, G i z = 2 ^ q i * (k : ℝ))
      (tree : TreeSpan y Set.univ (1+2*((sqrt (1 + 4*((U i^20)⁻¹)^2) - 1)/2))),
      let γ := (sqrt (1 + 4*((U i^20)⁻¹)^2) - 1)/2
      let w := ∑ j : SharedEdge (n i) (t i), (log (Fintype.card (edgeAlphabet (d i) j)) /
        log 2) * Q484.Tensor.δ (p '' edgeSupport j)
      siteDiameter p * (log (Fintype.card (∀ j, siteBasis (n i) (d i) (t i) j)) / log 2)
          ≤ cap * U i ^ 101 →
      0 ≤ w - t i * γ / 2 →
      geodesicCostBound p (siteBasis (n i) (d i) (t i))
        (grouped (n i) (d i) (t i) (R i))
        (w - t i * γ / 2 + ((0+10*max 1 (max A B))+2)*U i) → False := by
  intro q R
  filter_upwards [htimes, hu.eventually (eventually_ge_atTop 2),
    groupedExclusion1931 extension comparison boundary cap (0+10*max 1 (max A B))
      (1/2) (by norm_num) n d t hd G Z s c U D δ η b a hu ht hl he hb ha hD hscale]
    with i hti hui app
  intro T _ _ p hp inc y hy hG tree γ w hA hw main
  obtain ⟨hγ, lower⟩ := stationSaving1935 (U i) (t i) hui hti
  have hm : 0 ≤ ((0+10*max 1 (max A B))+2)*U i := by
    exact mul_nonneg (by linarith [le_max_left (1 : ℝ) (max A B)]) (by linarith)
  exact app p hp inc y hy hG _ γ (add_nonneg hw hm) hγ tree main hA le_rfl lower

#print axioms stationExclusion1936
end Q484.Spectral
