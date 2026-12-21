import JTree1616Assembly
import Q484.Spectral.TargetPullback
import Q484.Spectral.TargetKirszbraun

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem completeFiniteBound1622 {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) :
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → f.cost S x D V ≤ M) ↔
    (∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
      a * T.cost S y D V ≤ M) := by
  constructor
  · intro bound T ht a ha y short
    obtain ⟨m,c,n,metric,geo⟩ := ht.2
    have ext := Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)
    obtain ⟨p,hp,hshort⟩ := ext.extension S x a ha y short
    obtain ⟨f,hf⟩ := targetPullback T ht.1 a ha p hshort
    have h := bound f ⟨T,ht,a,p,hf⟩
    rw [hf.value S x D V,hp] at h
    exact h
  · rintro bound f ⟨T,ht,a,p,hf⟩
    rw [hf.value S x D V]
    apply bound T ht a hf.positive
    intro i j
    exact (hf.metric (x i) (x j)).symm.le.trans (f.short _ _)

#print axioms completeFiniteBound1622
end Q484.Unnumbered20
