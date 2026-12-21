import U28ActualBoundary
import U28Restriction

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Perimeter Q484.ExtensionsFull

theorem subsetOrdinaryInputsN6 (targets : Set ImageTarget)
    (hsub : targets ⊆ completeOrdinaryTargetsN6)
    (terminal : n6BoundaryIntegral targets) :
    (∀ T ∈ targets, T.ordinary) ∧
    (∀ T ∈ targets, T.kirszbraun) ∧ fixedTerminalFlux targets := by
  refine ⟨fun _ hT => (hsub hT).1, ?_, boundary_same_targetsN6 targets terminal⟩
  intro T hT
  obtain ⟨m, c, n, metric, geo⟩ := (hsub hT).2
  exact Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)

theorem weightedAuxiliaryExtensionN6 (targets : Set ImageTarget)
    (hsub : targets ⊆ completeOrdinaryTargetsN6)
    (terminal : n6BoundaryIntegral targets) (T : ImageTarget) (hT : T ∈ targets)
    {S V : Type} [Fintype S] (p : V → ℝ × ℝ) (output : S → V) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤
      cartesianLength (p (output i)) (p (output j))) :
    fixedTerminalFlux targets ∧ T.ordinary ∧ ∃ z : V → T.Y, z ∘ output = y ∧
      ∀ (edges : Finset (V × V)) (w : V × V → ℝ), (∀ e ∈ edges, 0 ≤ w e) →
        (∑ e ∈ edges, w e * T.dist (z e.1) (z e.2)) ≤
          ∑ e ∈ edges, w e * cartesianLength (p e.1) (p e.2) := by
  obtain ⟨ho, he, hf⟩ := subsetOrdinaryInputsN6 targets hsub terminal
  obtain ⟨z, hz, bound⟩ := u28_network_restriction T (he T hT) p output y short
  refine ⟨hf, ho T hT, z, hz, ?_⟩
  intro edges w hw
  exact Finset.sum_le_sum fun e h =>
    mul_le_mul_of_nonneg_left (bound e.1 e.2) (hw e h)

end Q484.Unnumbered20
