import Q484.Spectral.SJCompareN7
import Q484.Spectral.N6CanonicalExtension

namespace Q484.Spectral

theorem sjTrianglePrice23 (source : n6InjectiveExtension) : sjFullSiteN7 := by
  intro T ht fin
  obtain ⟨U,hu,e,price⟩ := source T ht.1
  refine ⟨U,hu,e,?_⟩
  intro D inst V hv
  exact price T.Y id Function.injective_id D V hv

#print axioms sjTrianglePrice23
end Q484.Spectral

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor

theorem firstSpectrumTrianglePrice23 (source : n6InjectiveExtension)
    (boundary : n6PricedBoundary {T | T.ordinary})
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (probeEuclideanTarget cost).ordinary := by
  obtain ⟨raw,h⟩ := plane
  exact firstSpectrumFullSiteN7 (sjTrianglePrice23 source) boundary
    ⟨probeEuclideanTarget (sjZeroCostN7 raw),sjPlaneOrdN7 h,id,fun _ _ => rfl⟩

#print axioms firstSpectrumTrianglePrice23
end Q484.Crystal.NeroFirstCopy
