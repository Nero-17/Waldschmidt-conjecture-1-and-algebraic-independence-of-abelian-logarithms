import Q484.Crystal.ExceptionNeroFirstQuotientAction
namespace Q484.Crystal.NeroFirstCopy
open MulOpposite
local notation "Mat" => Matrix (Fin 2) (Fin 2)
set_option maxHeartbeats 2500000

private theorem cupArrowTrace23 {K : Type} [Field K] [CharZero K]
    (A B : Mat K) (sq : A * A = -(1+1+1)) (ac : A * B = -(B * A)) :
    B 0 0 + B 1 1 = 0 := by
  have h := Matrix.trace_mul_comm A (B * A)
  rw [← mul_assoc, ac, neg_mul, mul_assoc, sq] at h
  simp only [mul_neg, mul_add, mul_one, neg_neg, Matrix.trace_neg, Matrix.trace_add] at h
  have ht : B.trace = 0 := by linear_combination h / 6
  simpa [Matrix.trace, Fin.sum_univ_two] using ht

theorem cupArrowDet23 {K H D : Type} [Field K] [CharZero K] [AddCommGroup H]
    [Module K H] [Ring D] (p : Dᵐᵒᵖ →+* Module.End K H)
    (b : Module.Basis (Fin 2) K H) (d j : D) (hd : d^2 = -3)
    (hj : j^2 = -1) (ha : j*d = -(d*j)) (l : Fin 4) :
    (LinearMap.toMatrix b b (p (op (firstQuotientArrow d j l)))).det =
      (firstQuotientScale l : K)^2 := by
  let r : Dᵐᵒᵖ →+* Mat K := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.comp p
  change (r (op (firstQuotientArrow d j l))).det = _
  let A := r (op d)
  let B := r (op j)
  have aa : A * A = -(1+1+1) := by
    have h := congrArg (fun z => r (op z)) hd
    simpa [A, pow_two, show (3 : D) = 1+1+1 by norm_num] using h
  have bb : B * B = -1 := by
    simpa [B, pow_two] using congrArg (fun z => r (op z)) hj
  have ab : A * B = -(B * A) := by
    simpa [A,B] using congrArg (fun z => r (op z)) ha
  have cc : (B*A)*(B*A) = -(1+1+1) := by
    rw [mul_assoc, ← mul_assoc A B A, ab, neg_mul, mul_neg, ← mul_assoc B,
      ← mul_assoc B, bb, neg_one_mul, neg_mul, neg_neg, aa]
  have ac : A * (B*A) = -((B*A)*A) := by rw [← mul_assoc, ab, neg_mul]
  have tb := cupArrowTrace23 A B aa ab
  have tc := cupArrowTrace23 A (B*A) aa ac
  have sb := congrArg (fun M : Mat K => M 0 0) bb
  have sc := congrArg (fun M : Mat K => M 0 0) cc
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
    Matrix.one_apply_eq] at sb sc
  have three : (3 : D) = 1+1+1 := by norm_num
  have four : (4 : D) = (1+1)+(1+1) := by norm_num
  have thirteen : (13 : D) = 4+4+4+1 := by norm_num
  fin_cases l
  · change (r (op (-4+3*j))).det = ((5 : ℕ) : K)^2
    simp only [four, three, op_add, op_neg, op_mul, op_one, map_add, map_neg, map_mul,
      map_one, show r (op j) = B from rfl, mul_add, mul_one, Matrix.det_fin_two,
      Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]
    norm_num
    rw [show B 1 1 = -B 0 0 by linear_combination tb]
    linear_combination -9 * sb
  · change (r (op 1)).det = ((1 : ℕ) : K)^2
    simp
  · change (r (op (-4-3*j))).det = ((5 : ℕ) : K)^2
    simp only [four, three, op_add, op_neg, op_mul, op_sub, op_one, map_add, map_neg,
      map_mul, map_sub, map_one, show r (op j) = B from rfl, mul_add, mul_one,
      Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply]
    norm_num
    rw [show B 1 1 = -B 0 0 by linear_combination tb]
    linear_combination -9 * sb
  · change (r (op (-13+3*(d*j)))).det = ((14 : ℕ) : K)^2
    simp only [thirteen, four, three, op_add, op_neg, op_mul, op_one, map_add, map_neg,
      map_mul, map_one, show r (op j) = B from rfl, show r (op d) = A from rfl,
      mul_add, mul_one, Matrix.det_fin_two, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]
    norm_num
    rw [show (B*A) 1 1 = -(B*A) 0 0 by linear_combination tc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -9 * sc

#print axioms cupArrowDet23
end Q484.Crystal.NeroFirstCopy
