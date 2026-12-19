import Q484.Crystal.TraceFinitePull
import Q484.Crystal.TraceGenericFiber
import Q484.Crystal.TraceFiberDegree
import Q484.CrystalFull.Deuring72VeluPoints

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull WeierstrassCurve.Affine

set_option maxHeartbeats 2200000 in
theorem firstDeuringRealVeluDegreeN7 {L : Type} [Field L] [CharZero L] [DecidableEq L]
    [Infinite L] [IsAlgClosed L] (law : TraceGenericFiber L)
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ pull) :
    letI := pull.toRingHom.toAlgebra
    Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker := by
  obtain ⟨P,Q,hg,h⟩ := trace_formula_exists A φ pull ev
  letI := pull.toRingHom.toAlgebra
  haveI : Module.Finite W.FunctionField V.FunctionField := trace_finite_pull V W pull
  haveI : CharZero W.FunctionField := by
    constructor
    intro m n hmn
    apply (Nat.cast_injective (R := L))
    apply (algebraMap L W.FunctionField).injective
    rw [map_natCast, map_natCast]
    exact hmn
  exact trace_fiber_degree φ pull (by infer_instance)
    (trace_generic_fiber law V W φ pull P Q hg h)

#print axioms firstDeuringRealVeluDegreeN7
end Q484.Crystal.NeroFirstCopy
