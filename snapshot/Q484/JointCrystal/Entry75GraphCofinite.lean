import Q484.CrystalFull.LiftFunctionField
import Q484.Crystal.TraceGermPullback

namespace Q484.JointCrystal
open Filter Q484.Crystal Q484.CrystalFull

theorem entry75GraphCofinite {k : Type*} [Field k] [DecidableEq k]
    {E : WeierstrassCurve k} [E.IsElliptic] {fc : AddMonoid.End E.toAffine.Point}
    {T : Bool × Bool → MvPolynomial Bool k} (graph : represents E T fc) :
    Tendsto fc cofinite cofinite := by
  letI : Finite fc.ker := finite_kernel_of_graph graph
  exact trace_kernel_cofinite fc

#print axioms entry75GraphCofinite
end Q484.JointCrystal
