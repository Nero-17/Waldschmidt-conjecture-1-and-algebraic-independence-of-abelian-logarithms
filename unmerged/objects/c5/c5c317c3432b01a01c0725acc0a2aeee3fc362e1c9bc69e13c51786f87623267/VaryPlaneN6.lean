import Q484.Unnumbered20.FirstCanonicalN6
import Q484.OneEquation.OrdinaryTargets
import Q484.Tensor.ProbePlaneSeed

namespace Q484.Unnumbered
open Q484.Spectral Q484.Tensor Q484.Perimeter Q484.Unnumbered20

theorem varyInputsN6 (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    (∀ T ∈ n6CatTargets, ProbeTargetData T) ∧
    (∀ T ∈ n6CatTargets, T.kirszbraun) ∧ fixedTerminalFlux n6CatTargets ∧
    (∃ cost, (probeEuclideanTarget cost).ordinary) := by
  obtain ⟨data,_,terminal⟩ := n6SharedBoundary n6CompleteTargets n6CatTargets
    n6CatSubset n6CompleteData (n6CanonicalExtension ext) priced
  obtain ⟨plane⟩ := Q484.HeightFull.n6PlanePullback n6CompleteTargets n6CompleteData flat
  obtain ⟨T,hT,f,hf⟩ := flat
  have seed := probePlaneSeed T hT.1 f hf
  have inputs := boundary_inputsN6 n6CatTargets data plane n6CatTargets
    (fun U hU S _ q => ⟨U,hU,q,fun _ _ => rfl,fun _ _ _ _ => rfl⟩)
    (fun _ h => h.2) terminal
  exact ⟨fun U hU => Q484.OneEquation.ordinary_data seed U ⟨hU.1,inputs.2.1 U hU⟩,
    inputs.2.1,inputs.2.2,seed⟩

noncomputable def varyPlaneN6 (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    PlanarInput (ProbeIndex δ) :=
  let inputs := varyInputsN6 ext priced flat
  ordinary_planar_input n6CatTargets inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2

#print axioms varyInputsN6
#print axioms varyPlaneN6
end Q484.Unnumbered
