import JActualMilneSiteFlux
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.OneEquation Real Filter Topology
open scoped Classical

theorem n50_recovery117 (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (y : S → ℝ × ℝ) (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    (q : S → T.Y) (hq : ∀ i j, T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) :
    ∃ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f ∧ targetImages ordinaryTargets f ∧
      ∀ (I : Type) [Fintype I] (site : I → S)
        (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        f.cost I (y ∘ site) D V = T.cost I (q ∘ site) D V ∧
        f.cost I (y ∘ site) D 0 = 0 ∧
        ∀ M : ℝ, f.cost I (y ∘ site) D V ≤ M → T.cost I (q ∘ site) D V ≤ M := by
  obtain ⟨f,hc,ho,h⟩ := milneSharedSitePullback extension comparison y T ht 1
    zero_lt_one q (by simpa only [one_mul] using hq)
  refine ⟨f,hc,ho,?_⟩
  intro I fi site D fd V
  rw [h I site D V,h I site D 0,ht.1.zero,one_mul,one_mul]
  exact ⟨rfl,rfl,fun _ hM => hM⟩

/- No injectivity or surjectivity of site. The same f precedes all choices
of I, site, D and V. The integral in milneSiteSample remains unchanged. -/
#print axioms n50_recovery117
#print axioms milneBoundaryOfSite
#print axioms milneSiteFlux
end Q484.Spectral
