import Q484.Crystal.TraceTransportRelated
import Q484.Crystal.TraceTransportGauge
namespace Q484.Crystal
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 5500000

theorem actualFrobOfReductions (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    (F : Matrix (Fin 2) (Fin 2) R)
    (red : ∀ n N : ℕ, ∀ P : TraceFrobAction
      (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) N
      (H.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
      (H.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^1),
      F.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) = P.matrix)
    (j : R →+* K) (u : K) (piShort : Matrix (Fin 2) (Fin 2) K)
    (frame : traceGauge (-u) * piShort * traceGauge u = F.map j) :
    piShort = traceGauge u * (c.matrix hv).map j * traceGauge (-u) := by
  have eq : F = c.matrix hv :=
    (trace_transport_complete_frob H H hv 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2).unique
      red (trace_complete_frob_reduce H H hv 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
  rw [← eq, ← frame, ← mul_assoc (traceGauge u) (traceGauge (-u) * piShort),
    ← mul_assoc (traceGauge u) (traceGauge (-u)), trace_gauge_mul_neg, one_mul,
    mul_assoc, trace_gauge_mul_neg, mul_one]
end Q484.Crystal
