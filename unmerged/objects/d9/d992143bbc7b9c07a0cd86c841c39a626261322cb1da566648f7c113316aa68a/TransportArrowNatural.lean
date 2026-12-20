import Q484.CrystalFull.TransportSourceSeparated
import Q484.Crystal.TraceTransportGauge
namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
set_option maxHeartbeats 2400000

private theorem arrow_adj_map {S : Type*} [CommRing S] (ι : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.map ι = (A.map ι).adjugate := by
  change ι.mapMatrix A.adjugate = (ι.mapMatrix A).adjugate
  rw [RingHom.map_adjugate]

theorem transport_arrow_separated [IsAdicComplete (Ideal.span {(p:R)}) R]
    (ι : R →+* K) (A B C D X Y : Matrix (Fin 2) (Fin 2) R)
    (ha : IsUnit (A.map ι))
    (sq : ∀ n : ℕ, let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      ∃ Z : Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1)),
        C.map π * X.map π = Z * A.map π ∧ D.map π * Y.map π = Z * B.map π) :
    D.map ι * Y.map ι = C.map ι * X.map ι * (A.map ι)⁻¹ * B.map ι := by
  have e : C * X * A.adjugate * B = A * A.adjugate * (D * Y) := by
    funext i
    apply IsHausdorff.funext' (Ideal.span {(p:R)})
    intro n j
    cases n with
    | zero => exact Ideal.Quotient.eq.mpr (by simp)
    | succ n =>
      let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      obtain ⟨Z,hx,hy⟩ := sq n
      have hm : (C * X * A.adjugate * B).map π = (A * A.adjugate * (D * Y)).map π := by
        simp only [Matrix.map_mul,arrow_adj_map]
        rw [hx,hy,mul_assoc Z,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.smul_mul,one_mul,mul_one]
      exact congrFun (congrFun hm i) j
  have he := congrArg (fun T => Matrix.map T ι) e
  simp only [Matrix.map_mul,arrow_adj_map] at he
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp ha
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,Matrix.smul_mul,he,Matrix.mul_adjugate,
    Matrix.smul_mul,one_mul,inv_smul_smul₀ hdet.ne_zero]

local notation "Mat" => Matrix (Fin 2) (Fin 2) K

theorem transport_arrow_short (A B C D X Y S T : Mat) (a b c d : K)
    (ha : IsUnit A) (hc : IsUnit C) (hs : IsUnit S) (ht : IsUnit T)
    (src : A * traceGauge (-a) * S⁻¹ = B * traceGauge (-b))
    (tgt : C * traceGauge (-c) * T⁻¹ = D * traceGauge (-d))
    (sq : D * Y = C * X * A⁻¹ * B) :
    (traceGauge d * Y * traceGauge (-b)) * S = T * (traceGauge c * X * traceGauge (-a)) := by
  have uc : IsUnit (traceGauge (-c)) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [trace_gauge_det]; exact isUnit_one)
  have ut : IsUnit T⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact ((Matrix.isUnit_iff_isUnit_det _).mp ht).inv)
  apply ((hc.mul uc).mul ut).mul_left_cancel
  conv => lhs; rw [tgt]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc D, trace_gauge_neg_mul, mul_one,
    sq, mul_assoc (C * X * A⁻¹), ← src, mul_assoc (C * X * A⁻¹), mul_assoc _ S⁻¹, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hs), mul_one, ← mul_assoc, mul_assoc (C * X),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha), mul_one,
    ← mul_assoc (C * traceGauge (-c) * T⁻¹), mul_assoc _ T⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ht), mul_one,
    ← mul_assoc, ← mul_assoc, mul_assoc C (traceGauge (-c)), trace_gauge_neg_mul, mul_one]

#print axioms transport_arrow_separated
#print axioms transport_arrow_short
end Q484.Crystal





