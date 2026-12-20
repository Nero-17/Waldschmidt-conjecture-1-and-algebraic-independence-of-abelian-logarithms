import Q484.CrystalFull.LiftShortAction
import Q484.Crystal.TraceTransportGauge

namespace Q484.CrystalFull
open Q484.Crystal

variable {K : Type*} [Field K]

theorem shortGauge_trace_det (c : K) (G : Matrix (Fin 2) (Fin 2) K) :
    (traceGauge (-c) * G * traceGauge c).trace = G.trace ∧
    (traceGauge (-c) * G * traceGauge c).det = G.det := by
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_gauge_mul_neg, one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, trace_gauge_det, trace_gauge_det, one_mul, mul_one]

theorem LiftShortAction.trace_det [CharZero K] [DecidableEq K]
    {E : WeierstrassCurve K} [E.IsElliptic] {a : AddMonoid.End E.toAffine.Point}
    {P : Matrix (Fin 2) (Fin 2) K} (h : LiftShortAction E a P) :
    ∃ (_ : DecidableEq E.toAffine.FunctionField) (A : TraceAtlas E.toAffine)
      (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
      (G : Module.End K (transportH1 E)),
      tracePullEval A a u ∧ transportCohomRealizes E E u G ∧
      P = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12) ∧
      P.trace = (transportCohomMatrix E E G).trace ∧ P.det = (transportCohomMatrix E E G).det := by
  obtain ⟨d,A,u,G,hu,hG,rfl⟩ := h
  exact ⟨d,A,u,G,hu,hG,rfl,shortGauge_trace_det _ _⟩

#print axioms LiftShortAction.trace_det
end Q484.CrystalFull
