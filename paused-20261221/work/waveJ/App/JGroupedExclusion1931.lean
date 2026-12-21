import JGroupedLimit1929
import JChainApplication1745
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Criterion Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem groupedExclusion1931 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (cap K c₀ : ℝ) (hc : 0 < c₀)
    (n d t : ℕ → ℕ)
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
    ∀ᶠ i in atTop, ∀ {T : Type} [Fintype T] [Nontrivial (ChainSites (n i))]
      (p : ChainSites (n i) → ℝ × ℝ) (hp : Function.Injective p)
      (inc : ChainSites (n i) ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
      (hG : ∀ z, ∃ k : ℤ, G i z = 2 ^ q i * (k : ℝ))
      (M γ : ℝ) (hM : 0 ≤ M) (hγ : γ ∈ Set.Icc (0 : ℝ) (1/2))
      (tree : TreeSpan y Set.univ (1+2*γ))
      (main : geodesicCostBound p (siteBasis (n i) (d i) (t i))
        (grouped (n i) (d i) (t i) (R i)) M),
      let w := ∑ j : SharedEdge (n i) (t i), (log (Fintype.card (edgeAlphabet (d i) j)) /
        log 2) * Q484.Tensor.δ (p '' edgeSupport j)
      siteDiameter p * (log (Fintype.card (∀ j, siteBasis (n i) (d i) (t i) j)) / log 2)
          ≤ cap * U i ^ 101 →
      M ≤ w - t i * γ / 2 + (K+2)*U i → c₀ * U i ^ 60 ≤ t i * γ → False := by
  intro q R
  obtain ⟨hq, hlim, _⟩ := groupedLimit1929 n d t hd G Z s c U D δ η b a
    hu ht hl he hb ha hD hscale
  filter_upwards [hd, hq, chainApplication1745 extension comparison boundary U _ cap
    hu hlim K c₀ hc] with i hi hqi app
  intro T _ _ p hp inc y hy hG M γ hM hγ tree main w hA hcost hlower
  have hcard : ∀ e : SharedEdge (n i) (t i), 0 < Fintype.card (edgeAlphabet (d i) e) := by
    rintro ⟨k, _ | j⟩
    · exact Fintype.card_pos_iff.mpr ⟨(⟨0, hi⟩ : Fin (d i))⟩
    · exact Fintype.card_pos_iff.mpr ⟨(0 : Fin 2)⟩
  refine app (@edgeSupport (n i) (t i)) (edgeAlphabet (d i)) hcard
    (fun _ => ⟨.inl 0, trivial⟩) (siteBasis (n i) (d i) (t i))
    (incidentEquiv (n i) (d i) (t i)) p hp inc y hy
    (R i ∘ (groupLegs (n i) (d i) (t i)).symm)
    ((G i ∘ (streamEntries (n i) (d i) (t i)).symm) ∘ (groupLegs (n i) (d i) (t i)).symm)
    (b i) (q i) ?_ (fun z => hG _) M (t i) γ hqi hM hγ tree main ?_ ?_ hcost hlower
  · intro z
    exact dyadicTrunc_denominator _ _ _
  · congr! <;> first | rfl | apply Subsingleton.elim
  · convert hA using 1 <;> congr! <;> first | rfl | apply Subsingleton.elim

#print axioms groupedExclusion1931
end Q484.Spectral
