import Q484.Crystal.TraceTransportRelated
import Q484.Crystal.TraceTransportGauge
namespace Q484.Crystal
set_option maxHeartbeats 4000000

theorem actualFrobGaugeSquare {R K : Type*} [CommRing R] [Field K]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (f : R →+* K)
    (a : TraceFrobRelated p r A A) (b : TraceFrobRelated p 0 A W)
    (w : TraceFrobRelated p r W W) (u v : K) :
    let T := traceGauge v * (b.matrix hv).map f * traceGauge (-u)
    let U := traceGauge u * (a.matrix hv).map f * traceGauge (-u)
    let V := traceGauge v * (w.matrix hv).map f * traceGauge (-v)
    V * T = T * U := by
  intro T U V
  have square : w.matrix hv * b.matrix hv = b.matrix hv * a.matrix hv := by
    exact (b.compose w (a.trans b) hv (by omega)).symm.trans
      (a.compose b (a.trans b) hv rfl)
  let m : Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) K := f.mapMatrix
  have mapped : (w.matrix hv).map f * (b.matrix hv).map f =
      (b.matrix hv).map f * (a.matrix hv).map f := by
    exact (map_mul m _ _).symm.trans ((congrArg m square).trans (map_mul m _ _))
  have cancel (x : K) (D : Matrix (Fin 2) (Fin 2) K) :
      traceGauge (-x) * (traceGauge x * D) = D := by
    rw [← mul_assoc, trace_gauge_neg_mul, one_mul]
  unfold V T U
  simp only [mul_assoc, cancel]
  simpa only [mul_assoc] using
    congrArg (fun D => traceGauge v * D * traceGauge (-u)) mapped
end Q484.Crystal
