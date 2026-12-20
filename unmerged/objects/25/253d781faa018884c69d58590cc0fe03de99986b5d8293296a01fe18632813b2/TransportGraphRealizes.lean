import Q484.CrystalFull.TransportGraphGeneric
import Q484.CrystalFull.TransportCohomSquare

namespace Q484.Crystal
open Q484.CrystalFull
universe u
variable {k : Type u} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
set_option maxHeartbeats 2100000

theorem transport_graph_realizes (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool k)
    (ga : represents E T a) (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hu : tracePullEval A a u) :
    ∃! U : Module.End k (transportH1 E), transportCohomRealizes E E u U := by
  haveI : Infinite E.toAffine.Point := infinite_affine_points _
  obtain ⟨f,F,hf,hF⟩ := transport_graph_generic E A a T ga
  have eq := trace_formula_unique A a f u hf hu
  subst f
  exact ⟨F,hF,fun _ h => transport_cohom_unique E E h hF⟩

end Q484.Crystal
