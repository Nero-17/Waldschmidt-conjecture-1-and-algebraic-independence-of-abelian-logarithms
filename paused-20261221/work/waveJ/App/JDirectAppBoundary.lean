import U28ActualBoundary
import U28CanonicalOrdinary
import JPack1431AppNetwork

namespace Q484.Unnumbered20
open Q484.Spectral Q484.HeightFull Q484.Tensor Q484.Perimeter Q484.ExtensionsFull

theorem canonicalBoundaryIntegral1431
    (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
    (boundary : n6PricedBoundary n6CompleteTargets) :
    n6BoundaryIntegral completeOrdinaryTargetsN6 :=
  (n6SharedBoundary n6CompleteTargets n6CatTargets n6CatSubset n6CompleteData
    extension boundary).2.2

theorem canonicalTransport1431
    (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
    (boundary : n6PricedBoundary n6CompleteTargets)
    (T : ImageTarget) (ht : T ∈ n6CatTargets)
    {S V : Type} [Fintype S] (x : V → ℝ × ℝ) (output : S → V) (q : S → T.Y)
    (hq : Function.Injective q)
    (short : ∀ i j, T.dist (q i) (q j) ≤ cartesianLength (x (output i)) (x (output j))) :
    fixedTerminalFlux completeOrdinaryTargetsN6 ∧ T.ordinary ∧ ∃ z : V → T.Y, z ∘ output = q ∧
      Function.Injective (z ∘ output) ∧
      ∀ (J : Type) [Fintype J] (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
        (edges : J → Finset (V × V)),
      (∑ j, (Real.log (Fintype.card (D j) : ℝ) / Real.log 2) *
        ∑ e ∈ edges j, T.dist (z e.1) (z e.2)) ≤
        ∑ j, (Real.log (Fintype.card (D j) : ℝ) / Real.log 2) *
          ∑ e ∈ edges j, cartesianLength (x e.1) (x e.2) := by
  obtain ⟨m, _, _, metric, _⟩ := ht.2
  letI : MetricSpace T.Y := m
  exact transportedNetworkBudget1431 completeOrdinaryTargetsN6 (fun _ h => h)
    (canonicalBoundaryIntegral1431 extension boundary) T T ht metric metric x output q q hq
    (fun _ _ => rfl) short

end Q484.Unnumbered20
