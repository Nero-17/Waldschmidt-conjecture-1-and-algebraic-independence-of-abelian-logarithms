import JActualHeightFrobReduction
namespace Q484.Crystal
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 5500000
local notation "J" => Ideal.span {(p:R)}

theorem actualFrobFromPDColumns (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    (F : Matrix (Fin 2) (Fin 2) R)
    (red : ∀ n : ℕ, ∃ N : ℕ, ∃ P : TraceFrobAction
      (traceTransportPadicPD p (R ⧸ J^(n+1))) N
      (H.map (Ideal.Quotient.mk (J^(n+1))))
      (H.map (Ideal.Quotient.mk (J^(n+1)))) (p^1),
      F.map (Ideal.Quotient.mk (J^(n+1))) = P.matrix)
    (j : R →+* K) (u : K) (piShort : Matrix (Fin 2) (Fin 2) K)
    (col : ∀ b : Fin 2, piShort.mulVec (fun a => traceGauge u a b) =
      (traceGauge u).mulVec (fun a => (F.map j) a b)) :
    piShort = traceGauge u * (c.matrix hv).map j * traceGauge (-u) := by
  refine actualFrobOfReductions H hv c F ?red j u piShort ?frame
  case frame =>
    have eq : piShort * traceGauge u = traceGauge u * F.map j := by
      ext a b
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (col b) a
    rw [mul_assoc, eq, ← mul_assoc, trace_gauge_neg_mul, one_mul]
  case red =>
    intro n N P
    obtain ⟨M,Q,hQ⟩ := red n
    have reduce := trace_complete_frob_reduce H H hv 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
    exact hQ.trans ((reduce n M Q).symm.trans (reduce n N P))
end Q484.Crystal

