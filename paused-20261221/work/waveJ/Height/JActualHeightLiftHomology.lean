import Q484.CrystalFull.LiftShortAction
namespace Q484.CrystalFull
open Q484.Crystal
set_option maxHeartbeats 4600000

theorem actualLiftHomologyRows {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (P : Matrix (Fin 2) (Fin 2) K) (act : LiftShortAction E a P) :
    ∃ (_ : DecidableEq E.toAffine.FunctionField) (A : TraceAtlas E.toAffine)
      (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
      (G : Module.End K (transportH1 E)),
      tracePullEval A a u ∧ transportCohomRealizes E E u G ∧
      let F := traceGauge (E.b₂/12) * P * traceGauge (-(E.b₂/12))
      ∀ i : Fin 2, G ((traceTransportBasis E.toAffine).equiv
        (if i = 0 then (1,0) else (0,1))) =
        (traceTransportBasis E.toAffine).equiv (F i 0, F i 1) := by
  obtain ⟨de,A,u,G,ev,real,h⟩ := act
  refine ⟨de,A,u,G,ev,real,?_⟩
  intro F i
  have eq : F = transportCohomMatrix E E G := by
    unfold F
    rw [h, ← mul_assoc (traceGauge _) (traceGauge _ * _),
      ← mul_assoc (traceGauge _) (traceGauge _), trace_gauge_mul_neg, one_mul,
      mul_assoc, trace_gauge_mul_neg, mul_one]
  rw [eq]
  apply (traceTransportBasis E.toAffine).equiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  fin_cases i <;> simp [transportCohomMatrix, traceTransportRowMatrix]
end Q484.CrystalFull
