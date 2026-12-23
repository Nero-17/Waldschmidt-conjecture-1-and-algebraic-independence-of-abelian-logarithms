import Q484Recovery115
import Q484Recovery117
import JActualMilnePricedBoundary
namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation Q484.Unnumbered20 Q484.ExtensionsFull Q484.Perimeter

/-- Terminals, chambers and the support bijections stay inside one boundary input.
The divisible error and the small dyadic error are the two parts of that input. -/
theorem n50_recovery114 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) :
    n6PricedBoundary n6CompleteTargets ∧
    n6BoundaryIntegral completeOrdinaryTargetsN6 ∧
    (∀ T ∈ completeOrdinaryTargetsN6, T.ordinary) ∧
    (∀ T ∈ completeOrdinaryTargetsN6, T.kirszbraun) ∧
    fixedTerminalFlux completeOrdinaryTargetsN6 := by
  have priced : n6PricedBoundary n6CompleteTargets :=
    sjBoundaryOfATG71N7 (n50_recovery115_plane boundary)
  have integral : n6BoundaryIntegral completeOrdinaryTargetsN6 :=
    canonicalBoundaryIntegral1431
      (n6CanonicalExtension (n7GeometrySourceExtension
        (n7ATGExtension (extensionFromATG25 extension comparison)))) priced
  exact ⟨priced,integral,completeOrdinaryInputsN6 integral⟩

theorem n50_recovery114_site (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (y : S → ℝ × ℝ) (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    (q : S → T.Y) (hq : ∀ i j, T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) :
    ∃ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f ∧
      ∀ (I : Type) [Fintype I] (site : I → S)
        (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ),
        f.cost I (y ∘ site) D V ≤ M → T.cost I (q ∘ site) D V ≤ M := by
  obtain ⟨f,hf,_,read⟩ := n50_recovery117 extension comparison y T ht q hq
  exact ⟨f,hf,fun I _ site D _ V => (read I site D V).2.2⟩
end Q484.Spectral
