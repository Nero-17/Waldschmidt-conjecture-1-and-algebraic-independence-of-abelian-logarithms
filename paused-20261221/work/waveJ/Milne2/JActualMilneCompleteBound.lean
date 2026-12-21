import JActualMilneCompletePullback
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.OneEquation Real
open scoped Classical

theorem milneCompleteBound (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (y : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) :
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → f.cost S y D V ≤ M) ↔
    (∀ T ∈ n6CompleteTargets, ∀ a : ℝ, 0 < a → ∀ q : S → T.Y,
      (∀ i j, a * T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) →
        a * T.cost S q D V ≤ M) := by
  constructor
  · intro bound T ht a ha q hq
    obtain ⟨f,hf,_,price⟩ := milneCompletePullback extension comparison y T ht a ha q hq
    exact (price D V).symm.trans_le (bound f hf)
  · rintro bound f ⟨T,ht,a,p,hf⟩
    rw [hf.value]
    refine bound T (n6CatSubset ht) a hf.positive (p ∘ y) ?_
    intro i j
    exact (hf.metric (y i) (y j)).symm.trans_le (f.short _ _)

end Q484.Spectral
