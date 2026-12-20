import Q484.Tensor.ProbeCells
import Q484.Tensor.ProbeFrob

namespace Q484.Tensor
open Q484.Spectral Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R : ℕ} {J B : Type} [Fintype J] [Fintype B]
  {P : J → FixedPorts r R} {U : B → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)
  (E Z G : CellArray c ℝ)

local instance : DecidableEq (J ⊕ B) := fun _ _ => Classical.propDecidable _

theorem probeRelativeError :
    Real.sqrt (frobeniusSq (fun x y => (probeLift c d E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix (probeJoin c d))) =
    Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) :=
  probeFrobRatio (probeRows c d) (probeCols P U)
    (fun x y => (probeLift c d E x y : ℂ)) (latticeCellMatrix (probeJoin c d))
    (fun x y => (E x y : ℂ)) (latticeCellMatrix c) (latticeCellMatrix d)
    (probeLift_entry c d E) (probeMatrix_entry c d) (probeFrobPos d)

end
end Q484.Tensor


