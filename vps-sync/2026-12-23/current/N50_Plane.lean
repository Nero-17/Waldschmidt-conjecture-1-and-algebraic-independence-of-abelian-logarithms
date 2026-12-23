import Q484.Main.LogarithmsRankFromATG25
import Q484.Spectral.PlanarDirectionFlux

namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation MeasureTheory
open scoped Classical

/-- Appendix B.1, lines 5130–5139. ATG 0a7d702ba75d, with the same
ordinary targets for extension and the terminal estimate. -/
theorem n50_plane (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    (flat : atgComplexFlat25) :
    (∀ T ∈ ordinaryTargets, T.ordinary) ∧
    (∀ T ∈ ordinaryTargets, T.kirszbraun) ∧
    (∀ T ∈ ordinaryTargets, T.extension) ∧
    fixedTerminalFlux ordinaryTargets ∧
    (∃ cost, (probeEuclideanTarget cost).ordinary) ∧
    ∀ {r : ℕ} (x : Fin r → ℝ × ℝ) (s : Finset (Fin r)) (h : s.Nonempty),
      (∫ d, s.sup' h (fun j => direction d (x j)) ∂directionMeasure) =
        δ (s.image x) := by
  obtain ⟨flux, seed⟩ := inputsFromATG25 extension comparison boundary flat
  refine ⟨fun _ ht => ht.1, fun _ ht => ht.2, ?_, flux, seed, ?_⟩
  · intro T ht
    exact ImageTarget.kirszbraun.extension ht.2
  · intro r x s h
    exact directionFluxIntegral x s h

end Q484.Spectral
