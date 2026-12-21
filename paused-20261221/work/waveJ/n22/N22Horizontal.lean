import Q484.Crystal.TraceTransportRecurrence

namespace Q484.Crystal

open Matrix
variable {A : Type*} [CommRing A]

/-- The Euler derivative on the coefficient polydisk kills precisely the
constant series.  The normalized Frobenius is therefore its value at zero. -/
theorem n22_horizontal_product
    (D : Matrix (Fin 2) (Fin 2) A → Matrix (Fin 2) (Fin 2) A)
    (ev : A →+* A)
    (leibniz : ∀ X Y, D (X * Y) = D X * Y + X * D Y)
    (constant : ∀ X, D X = 0 → X = X.map ev)
    (P Q F M N : Matrix (Fin 2) (Fin 2) A)
    (hP : D P = M * P) (hQ : D Q = N * Q)
    (hF : D F = N * F - F * M)
    (p0 : P.map ev = 1) (q0 : Q.map ev = 1)
    (dq : Q.det = 1) :
    F * P = Q * F.map ev := by
  have hr : Q * Q.adjugate = 1 := by rw [Matrix.mul_adjugate, dq, one_smul]
  have hl : Q.adjugate * Q = 1 := by rw [Matrix.adjugate_mul, dq, one_smul]
  have hprod : D (F * P) = N * (F * P) := by
    rw [leibniz, hF, hP, sub_mul, mul_assoc, mul_assoc, sub_add_cancel]
  have e : D (Q.adjugate * (F * P)) = 0 := by
    have ew := leibniz Q (Q.adjugate * (F * P))
    rw [← mul_assoc Q Q.adjugate, hr, one_mul, hprod, hQ,
      mul_assoc N Q, ← mul_assoc Q Q.adjugate, hr, one_mul] at ew
    have ez : Q * D (Q.adjugate * (F * P)) = 0 := by
      exact add_left_cancel (ew.symm.trans (add_zero _).symm)
    rw [← one_mul (D _), ← hl, mul_assoc, ez, mul_zero]
  have h := constant _ e
  have ha := trace_transport_initial Q ev dq q0
  have hmap (X Y : Matrix (Fin 2) (Fin 2) A) :
      (X * Y).map ev = X.map ev * Y.map ev := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [hmap, hmap, ha, p0, one_mul, mul_one] at h
  rw [← h, ← mul_assoc, hr, one_mul]

/-- Apply the actual inverse recurrence to the normalized horizontal product. -/
theorem n22_horizontal_inverse
    (D : Matrix (Fin 2) (Fin 2) A → Matrix (Fin 2) (Fin 2) A)
    (ev φ : A →+* A)
    (leibniz : ∀ X Y, D (X * Y) = D X * Y + X * D Y)
    (constant : ∀ X, D X = 0 → X = X.map ev)
    (P F M N U : Matrix (Fin 2) (Fin 2) A)
    (hP : D P = M * P) (hQ : D (P.map φ) = N * P.map φ)
    (hF : D F = N * F - F * M)
    (p0 : P.map ev = 1) (q0 : (P.map φ).map ev = 1)
    (dp : P.det = 1) (dq : (P.map φ).det = 1)
    (hu : U * F.map ev = 1) :
    P.adjugate = U * P.adjugate.map φ * F :=
  trace_transport_recurrence P F (F.map ev) U φ dp
    (n22_horizontal_product D ev leibniz constant P (P.map φ) F M N hP hQ hF p0 q0 dq) hu

end Q484.Crystal
