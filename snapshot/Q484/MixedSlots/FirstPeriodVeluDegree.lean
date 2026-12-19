import Q484.MixedSlots.FirstPeriodVeluSeparable
import Q484.Crystal.TraceGenericFiber
import Q484.Crystal.TraceFiberDegree

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine

theorem firstPeriodVeluDegree {L : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [CharP L 3] [PerfectRing L 3]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [CharP V.FunctionField 3] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (law : TraceGenericFiber L) (A : TraceAtlas V) (q : V.Point →+ W.Point) [Finite q.ker]
    (f : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A q f)
    (ord : (A.F 0 (f (-traceGenericX W / traceGenericY W))).order = 1) :
    letI := f.toRingHom.toAlgebra
    Module.finrank W.FunctionField V.FunctionField = Nat.card q.ker := by
  obtain ⟨P,Q,hg,h⟩ := trace_formula_exists A q f ev
  exact trace_fiber_degree q f (firstPeriodVeluSeparable (W := W) A f ord)
    (trace_generic_fiber law V W q f P Q hg h)

#print axioms firstPeriodVeluDegree
end Q484.MixedSlots
