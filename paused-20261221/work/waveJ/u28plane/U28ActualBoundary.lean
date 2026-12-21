import Q484.Unnumbered20.BoundaryPaperN6

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Perimeter Q484.ExtensionsFull
open scoped Classical

/-- The same complete targets are used for integration and for the uniform bound. -/
theorem boundary_same_targetsN6 (targets : Set ImageTarget)
    (terminal : n6BoundaryIntegral targets) : fixedTerminalFlux targets := by
  exact fixedOfUnitN6 targets (n6FluxBoundary terminal)

/-- Membership retains the actual ordinary functional and the CAT(0) metric. -/
def completeOrdinaryTargetsN6 : Set ImageTarget :=
  {T | T.ordinary ∧ ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
    (∀ u v, T.dist u v = dist u v) ∧
    ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
      dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2}

theorem completeOrdinaryInputsN6 (terminal : n6BoundaryIntegral completeOrdinaryTargetsN6) :
    (∀ T ∈ completeOrdinaryTargetsN6, T.ordinary) ∧
    (∀ T ∈ completeOrdinaryTargetsN6, T.kirszbraun) ∧
    fixedTerminalFlux completeOrdinaryTargetsN6 := by
  refine ⟨fun _ h => h.1, ?_, boundary_same_targetsN6 _ terminal⟩
  intro T hT
  obtain ⟨m, c, n, metric, geo⟩ := hT.2
  exact Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)

#print axioms completeOrdinaryInputsN6
end Q484.Unnumbered20
