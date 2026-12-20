import Q484.Boundary25.Flux
import Q484.Perimeter.FlatLaw

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter

noncomputable def planarFromATG25 (source : n7PositiveExtension)
    (ref : ATG58Boundary71Plane25) (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw) :
    PlanarInput (ProbeIndex δ) :=
  let inputs := firstSpectrumBoundary25 source ref plane
  ordinary_planar_input ordinaryTargets (ordinary_data inputs.2)
    (fun _ h => h.2) inputs.1 inputs.2

#print axioms planarFromATG25
end Q484.Crystal.NeroFirstCopy
