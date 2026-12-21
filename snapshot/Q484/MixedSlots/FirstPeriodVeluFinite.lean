import Q484.Crystal.TraceFinitePull
import Q484.Crystal.TraceFormulaCompose

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine

theorem firstPeriodVeluFinite {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (q : V.Point →+ W.Point)
    (p : W.FunctionField →ₐ[L] V.FunctionField) (ep : tracePullEval A q p) :
    letI := p.toRingHom.toAlgebra
    tracePullEval A q p ∧ FiniteDimensional W.FunctionField V.FunctionField := by
  letI := p.toRingHom.toAlgebra
  exact ⟨ep, trace_finite_pull V W p⟩

#print axioms firstPeriodVeluFinite
end Q484.MixedSlots
