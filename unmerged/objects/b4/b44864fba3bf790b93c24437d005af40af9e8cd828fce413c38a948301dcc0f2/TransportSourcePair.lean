import Q484.CrystalFull.TransportSourceSquare
namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
set_option maxHeartbeats 1400000

theorem transport_source_pair [IsAdicComplete (Ideal.span {(p:R)}) R]
    (ι : R →+* K) (A B X Y : Matrix (Fin 2) (Fin 2) R)
    (ha : IsUnit (A.map ι))
    (sq : ∀ n : ℕ, let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      ∃ Z : Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1)),
        A.map π * X.map π = Z * A.map π ∧ B.map π * Y.map π = Z * B.map π)
    (x y : K) (C : Matrix (Fin 2) (Fin 2) K) (cu : IsUnit C)
    (h : A.map ι * traceGauge (-x) * C = B.map ι * traceGauge (-y)) :
    C⁻¹ * (traceGauge x * X.map ι * traceGauge (-x)) * C =
      traceGauge y * Y.map ι * traceGauge (-y) := by
  have hb := transport_source_separated (p:=p) ι A B X Y ha sq
  have ha' := transport_source_separated (p:=p) ι A A X X ha (by
    intro n
    obtain ⟨Z,e,_⟩ := sq n
    exact ⟨Z,e,e⟩)
  have hg : IsUnit (traceGauge (-x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [trace_gauge_det]; exact isUnit_one)
  apply (ha.mul hg |>.mul cu).mul_left_cancel
  rw [← mul_assoc _ _ C,← mul_assoc _ C⁻¹,mul_assoc _ C C⁻¹,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp cu),mul_one]
  conv_rhs => rw [h]
  simp only [← mul_assoc]
  rw [mul_assoc _ (traceGauge (-x)) (traceGauge x),trace_gauge_neg_mul,mul_one,
    mul_assoc _ (traceGauge (-y)) (traceGauge y),trace_gauge_neg_mul,mul_one,ha',hb,
    mul_assoc _ (A.map ι),mul_assoc _ (_ * traceGauge (-x)),h]
  simp only [mul_assoc]
#print axioms transport_source_pair
end Q484.Crystal
