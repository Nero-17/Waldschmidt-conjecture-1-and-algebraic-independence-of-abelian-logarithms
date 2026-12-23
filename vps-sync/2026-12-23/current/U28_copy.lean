import JGeodesicBound1625
import JTree1616Degenerate
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem u28_copy (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S J U : Type} [Fintype S] [Fintype J] [Nonempty J] [Fintype U]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) {L : ℝ} (tree : TreeSpan x Set.univ L)
    (D : S → Type) [∀ i, Fintype (D i)] (V : J → (∀ i, D i) → ℂ)
    (B : J → ℝ) (hb : ∀ j, 0 ≤ B j)
    (bound : ∀ j, geodesicCostBound p D (V j) (B j)) :
    geodesicCostBound p D (∑ j, V j)
      (Finset.univ.sup' Finset.univ_nonempty B + L * (log (Fintype.card J) / log 2)) := by
  have le (j : J) : B j ≤ Finset.univ.sup' Finset.univ_nonempty B :=
    Finset.le_sup' B (Finset.mem_univ j)
  obtain ⟨j⟩ := ‹Nonempty J›
  apply (geodesicCostBound_iff extension comparison _ _ _ _).mpr
  intro f hf
  apply completeOrdinarySumAll1616 f hf p e x he tree ((hb j).trans (le j)) D V
  intro k
  exact ((geodesicCostBound_iff extension comparison _ _ _ _).mp (bound k) f hf).trans (le k)
end Q484.Unnumbered20
