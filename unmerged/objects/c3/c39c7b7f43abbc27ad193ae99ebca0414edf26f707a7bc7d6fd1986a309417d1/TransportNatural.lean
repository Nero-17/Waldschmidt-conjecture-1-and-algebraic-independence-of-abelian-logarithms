import Q484.CrystalFull.TransportStable
import Q484.Crystal.TraceTransportGauge

namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [Field K] {p r s : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W Z : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic]
    [W.IsElliptic] [Z.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (f : R →+* K)
set_option maxHeartbeats 2000000

theorem transport_frob_square (a : TraceFrobRelated p s A B)
    (b : TraceFrobRelated p s W Z) (l : TraceFrobRelated p r A W)
    (j : TraceFrobRelated p r B Z) :
    (b.matrix hv).map f * (l.matrix hv).map f =
      (j.matrix hv).map f * (a.matrix hv).map f := by
  rw [← Matrix.map_mul,← Matrix.map_mul,← l.compose b (l.trans b) hv rfl,
    a.compose j (l.trans b) hv (Nat.add_comm _ _)]

theorem transport_frob_natural (k : TraceFrobRelated p r W W)
    (h : TraceFrobRelated p r Z Z) (U V : Matrix (Fin 2) (Fin 2) K)
    (iu : U * (k.matrix hv).map f = 1) (iv : V * (h.matrix hv).map f = 1)
    (n m : ℕ) (l : TraceFrobRelated p (r*n) A W) (j : TraceFrobRelated p (r*m) B Z)
    (a : TraceFrobRelated p s A B) (b : TraceFrobRelated p s W Z) :
    (b.matrix hv).map f * (U^n * (l.matrix hv).map f) =
      V^m * (j.matrix hv).map f * (a.matrix hv).map f := by
  have right : (k.matrix hv).map f * U = 1 := mul_eq_one_comm.mp iu
  have step : (b.matrix hv).map f * U = V * (b.matrix hv).map f := by
    calc
      _ = V * ((h.matrix hv).map f * (b.matrix hv).map f) * U := by
        rw [← mul_assoc,iv,one_mul]
      _ = _ := by
        rw [← transport_frob_square hv f b b k h,mul_assoc,mul_assoc,right,mul_one]
  have iter (d : ℕ) : (b.matrix hv).map f * U^d = V^d * (b.matrix hv).map f := by
    induction d with
    | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
    | succ d ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,step,mul_assoc]
  obtain ⟨l',hl⟩ := transport_stable_add k hv f U iu n m l
  obtain ⟨j',hj⟩ := transport_stable_add h hv f V iv m n j
  revert hj j'
  rw [Nat.add_comm m n]
  intro j' hj
  rw [← hl,← hj,← mul_assoc,iter,mul_assoc,transport_frob_square hv f a b l' j',mul_assoc]

theorem transport_short_natural (F G P Q : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (square : F * P = Q * G) :
    (traceGauge d * F * traceGauge (-c)) * (traceGauge c * P * traceGauge (-a)) =
      (traceGauge d * Q * traceGauge (-b)) * (traceGauge b * G * traceGauge (-a)) := by
  simp only [mul_assoc]
  rw [← mul_assoc (traceGauge (-c)) (traceGauge c),trace_gauge_neg_mul,one_mul,
    ← mul_assoc (traceGauge (-b)) (traceGauge b),trace_gauge_neg_mul,one_mul,
    ← mul_assoc F P,square,mul_assoc]

end Q484.Crystal
