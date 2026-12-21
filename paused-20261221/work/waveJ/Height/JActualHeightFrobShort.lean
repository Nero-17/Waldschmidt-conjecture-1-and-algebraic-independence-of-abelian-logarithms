import Q484.Crystal.TraceTransportRelated
import Q484.Crystal.TraceTransportGauge
namespace Q484.Crystal
set_option maxHeartbeats 4000000

theorem actualFrobShort {R K : Type*} [CommRing R] [Field K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (f : R →+* K)
    (a : TraceFrobRelated p 1 A A) (b : TraceFrobRelated p 0 A W)
    (c : TraceFrobRelated p 0 W A) (w : TraceFrobRelated p 1 W W) :
    let g := -((f W.a₁)^2 + 4 * f W.a₂) / 12
    let T := traceGauge g * (b.matrix hv).map f
    let U := (c.matrix hv).map f * traceGauge (-g)
    T * U = 1 ∧ U * T = 1 ∧
      traceGauge g * (w.matrix hv).map f * traceGauge (-g) =
        T * (a.matrix hv).map f * U := by
  intro g T U
  have bc : b.matrix hv * c.matrix hv = 1 :=
    (c.compose b (c.trans b) hv rfl).symm.trans ((c.trans b).identity hv rfl)
  have cb : c.matrix hv * b.matrix hv = 1 :=
    (b.compose c (b.trans c) hv rfl).symm.trans ((b.trans c).identity hv rfl)
  have eq : w.matrix hv = b.matrix hv * (a.matrix hv * c.matrix hv) := by
    rw [(c.trans a).compose b w hv rfl, c.compose a (c.trans a) hv rfl]
  let m : Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) K := f.mapMatrix
  change (traceGauge g * m (b.matrix hv)) * (m (c.matrix hv) * traceGauge (-g)) = 1 ∧
    (m (c.matrix hv) * traceGauge (-g)) * (traceGauge g * m (b.matrix hv)) = 1 ∧
    traceGauge g * m (w.matrix hv) * traceGauge (-g) =
      (traceGauge g * m (b.matrix hv)) * m (a.matrix hv) *
        (m (c.matrix hv) * traceGauge (-g))
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (m _) (m _) _, ← map_mul, bc, map_one,
      one_mul, trace_gauge_mul_neg]
  · rw [mul_assoc, ← mul_assoc (traceGauge (-g)) (traceGauge g) _,
      trace_gauge_neg_mul, one_mul, ← map_mul, cb, map_one]
  · rw [eq, map_mul, map_mul]
    simp only [mul_assoc]

end Q484.Crystal
