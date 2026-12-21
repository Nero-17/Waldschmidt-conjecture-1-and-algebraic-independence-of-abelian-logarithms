import JActualMilneCompletePullback
import JOrdinaryAppInsert
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.OneEquation Real Filter Topology
open scoped Classical

theorem milneSharedSitePullback (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (y : S → ℝ × ℝ) (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    (a : ℝ) (ha : 0 < a) (q : S → T.Y)
    (hq : ∀ i j, a * T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) :
    ∃ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f ∧ targetImages ordinaryTargets f ∧
      ∀ (I : Type) [Fintype I] (site : I → S)
        (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        f.cost I (y ∘ site) D V = a * T.cost I (q ∘ site) D V := by
  obtain ⟨f,hc,ho,price⟩ := milneCompletePullback extension comparison y T ht a ha q hq
  refine ⟨f,hc,ho,?_⟩
  intro I _ site D _ V
  obtain ⟨U,hu,b,p,hf⟩ := hc
  obtain ⟨_,_,n,_⟩ := ht.2
  letI : Nonempty T.Y := n
  have h := price (incidenceBasis site D) (incidenceTensor site D V)
  rw [hf.value,completeOrdinaryInsertion U hu (p ∘ y) site D V,
    ordinaryInsertion T ht.1 q site D V] at h
  rw [hf.value]
  exact h

theorem milneSitePrice (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (y : S → ℝ × ℝ) {I : Type} [Fintype I] (site : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) {M : ℝ}
    (bound : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost I (y ∘ site) D V ≤ M) :
    ∀ T ∈ n6CompleteTargets, ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) →
      T.cost I (q ∘ site) D V ≤ M := by
  intro T ht q hq
  obtain ⟨f,hc,_,price⟩ := milneSharedSitePullback extension comparison y T ht 1
    zero_lt_one q (by simpa only [one_mul] using hq)
  have h := bound f hc
  rw [price I site D V,one_mul] at h
  exact h

#print axioms milneSitePrice
end Q484.Spectral
