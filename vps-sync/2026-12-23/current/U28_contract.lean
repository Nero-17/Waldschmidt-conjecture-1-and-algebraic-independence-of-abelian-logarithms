import U28_extend
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem u28_contract (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S J U R : Type} [Fintype S] [Fintype J] [DecidableEq J] [Fintype U] [Fintype R]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L : ℝ} (tree : TreeSpan x Set.univ L)
    (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : ∀ j, (∀ i, D j i) → ℂ)
    (site : R → S) (E : R → Type) [∀ i, Fintype (E i)]
    (W : (∀ i, E i) → ℂ)
    (A : ∀ i, Matrix (incidenceBasis site E i) (∀ j, D j i) ℂ)
    (out : contractSites A (siteProduct V) = incidenceTensor site E W)
    (B : J → ℝ) (hb : ∀ j, 0 ≤ B j)
    (bound : ∀ j, geodesicLogBound p (D j) (V j) (B j)) :
    geodesicLogBound (p ∘ site) E W (∑ j, B j) := by
  have hM : 0 ≤ ∑ j, B j := Finset.sum_nonneg (fun j _ => hb j)
  apply (eraseAuxiliary1631 extension comparison p site E W hM).mp
  apply (geodesicLogBound_iff _ _ _ hM).mpr
  have h := geodesicContractedSum1625 extension comparison p e x he tree hM D
    (fun _ : Unit => V) (incidenceBasis site E) (fun _ => A)
    (fun _ => B) (fun _ => hb) (fun _ => le_rfl)
    (fun _ j => (geodesicLogBound_iff _ _ _ (hb j)).mp (bound j))
  simpa [out] using h
end Q484.Unnumbered20
