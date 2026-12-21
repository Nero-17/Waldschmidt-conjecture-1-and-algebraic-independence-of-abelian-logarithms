import JTree1616Product
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem completeContractedSum1616 {S J I U : Type}
    [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [Fintype U]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : I → ∀ j, (∀ i, D j i) → ℂ) (E : S → Type) [∀ i, Fintype (E i)]
    (A : I → ∀ i, Matrix (E i) (∀ j, D j i) ℂ)
    (B : I → J → ℝ) (hb : ∀ k j, 0 ≤ B k j) (budget : ∀ k, (∑ j, B k j) ≤ M)
    (bound : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      ∀ k j, f.cost S p (D j) (V k j) ≤ B k j) :
    ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost S p E (∑ k, contractSites (A k) (siteProduct (V k))) ≤
        M + L * (log (Fintype.card I) / log 2) := by
  intro f hf
  refine completeOrdinarySumAll1616 f hf p e x he tree hM E
    (fun k => contractSites (A k) (siteProduct (V k))) ?_
  intro k
  exact (completeContractProduct1616 f hf p D (V k) E (A k) (B k) (hb k)
    (bound f hf k)).trans (budget k)
end Q484.Unnumbered20
