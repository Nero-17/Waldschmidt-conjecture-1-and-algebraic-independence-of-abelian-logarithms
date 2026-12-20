import Q484.CrystalFull.TransportShortGraph
namespace Q484.Crystal
variable {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
set_option maxHeartbeats 1800000

theorem transport_normalized_graph (U F C S P B A Y : Mat) (n : ℕ)
    (x y : K) (inv : U * F = 1) (comm : Commute A F)
    (norm : U^n * S = B) (eq : S * traceGauge (-x) * P = A * (S * traceGauge (-x)))
    (h : B * traceGauge (-x) * C = Y * traceGauge (-y))
    (Z : Mat) (hz : Z * Y = 1) (hc : IsUnit C) :
    C⁻¹ * P * C = traceGauge y * Z * A * Y * traceGauge (-y) := by
  have right := mul_eq_one_comm.mp inv
  have cv : Commute A U := by
    show A * U = U * A
    calc
      A * U = U * F * A * U := by rw [inv,one_mul]
      _ = U * A := by rw [mul_assoc U F A, ← comm.eq,← mul_assoc,mul_assoc,right,mul_one]
  have src : B * traceGauge (-x) * P = A * (B * traceGauge (-x)) := by
    rw [← norm,mul_assoc (U^n),mul_assoc (U^n),eq,← mul_assoc (U^n),
      ← (cv.pow_right n).eq,mul_assoc]
  have left : (traceGauge y * Z) * (Y * traceGauge (-y)) = 1 := by
    rw [mul_assoc,← mul_assoc Z,hz,one_mul,trace_gauge_mul_neg]

  have ci : C⁻¹ = (traceGauge y * Z) * (B * traceGauge (-x)) := by
    apply hc.mul_right_cancel
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hc),mul_assoc,h,left]
  rw [ci,mul_assoc (traceGauge y * Z) _ P,src,mul_assoc (traceGauge y * Z) _ C,
    mul_assoc A _ C,h]
  simp only [mul_assoc]
#print axioms transport_normalized_graph
end Q484.Crystal
