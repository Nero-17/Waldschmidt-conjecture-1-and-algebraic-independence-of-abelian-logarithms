import JGeodesicBound1625
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem geodesicContractedSum1625 (extension : atg33Placement25) (comparison : atg34Comparison25) {S J I U : Type}
    [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [Fintype U]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : I → ∀ j, (∀ i, D j i) → ℂ) (E : S → Type) [∀ i, Fintype (E i)]
    (A : I → ∀ i, Matrix (E i) (∀ j, D j i) ℂ)
    (B : I → J → ℝ) (hb : ∀ k j, 0 ≤ B k j) (budget : ∀ k, (∑ j, B k j) ≤ M)

    (bound : ∀ k j, geodesicCostBound p (D j) (V k j) (B k j)) :
    geodesicCostBound p E (∑ k, contractSites (A k) (siteProduct (V k)))
      (M + L * (log (Fintype.card I) / log 2)) := by
  apply (geodesicCostBound_iff extension comparison _ _ _ _).mpr
  apply completeContractedSum1616 p e x he tree hM D V E A B hb budget
  intro f hf k j
  exact (geodesicCostBound_iff extension comparison _ _ _ _).mp (bound k j) f hf

#print axioms geodesicContractedSum1625
end Q484.Unnumbered20
