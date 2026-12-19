import Q484.Spectral.SJCompareN7
import Q484.HeightFull.N7ATGExtension

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor

theorem firstSpectrumActualInjective23
    (source : n7PositiveExtension)
    (flux : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (probeEuclideanTarget cost).ordinary := by
  obtain ⟨raw,h⟩ := plane
  have ord : n6CatTargets ⊆ ordinaryTargets := by
    intro U hu
    obtain ⟨m,hcomplete,hne,metric,geo⟩ := hu.2
    exact ⟨hu.1, Q484.Unnumbered.planeExtensionN6 U metric (Q484.Unnumbered.catPlaneN6 geo)⟩
  exact spectralInputs_of_unit n6CatTargets ord
    (n6CanonicalFlux (n6CanonicalExtension (n7GeometrySourceExtension
      (n7ATGExtension source))) (sjBoundaryOfATG71N7 flux))
    ⟨probeEuclideanTarget (sjZeroCostN7 raw),sjPlaneOrdN7 h,id,fun _ _ => rfl⟩

#print axioms firstSpectrumActualInjective23
end Q484.Crystal.NeroFirstCopy
