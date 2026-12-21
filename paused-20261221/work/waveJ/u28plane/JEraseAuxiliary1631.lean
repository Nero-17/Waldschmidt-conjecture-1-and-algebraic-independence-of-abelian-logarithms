import JScaleTargetNetwork
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Forget auxiliary vertices after the contraction, including coincident sites. -/
theorem eraseAuxiliary1631 (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S R : Type} [Fintype S] [Fintype R]
    (p : S → ℝ × ℝ) (site : R → S)
    (D : R → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M : ℝ} (hM : 0 ≤ M) :
    geodesicLogBound p (incidenceBasis site D) (incidenceTensor site D V) M ↔
    geodesicLogBound (p ∘ site) D V M := by
  rw [geodesicLogBound_iff _ _ _ hM, geodesicLogBound_iff _ _ _ hM,
      geodesicCostBound_iff extension comparison, geodesicCostBound_iff extension comparison]
  apply forall_congr'
  intro f
  apply forall_congr'
  rintro ⟨T,ht,a,q,hf⟩
  obtain ⟨m,c,n,metric,geo⟩ := ht.2
  letI : Nonempty T.Y := n
  rw [hf.value S p, hf.value R (p ∘ site), ordinaryInsertion T ht.1]
  rfl

#print axioms eraseAuxiliary1631
#print axioms geodesicNetworkLog
#print axioms geodesicLogBound.scaleActual
end Q484.Unnumbered20
