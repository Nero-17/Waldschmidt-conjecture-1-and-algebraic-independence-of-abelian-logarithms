import Mathlib

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1200000

theorem firstCMFactor (P U C : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ)
    (hP : P.det ≠ 0) (hU : U.det ≠ 0)
    (hp : C * P = P * !![a,0;0,-a]) (hu : C * U = U * !![a,0;0,-a])
    (ha : a ≠ 0) :
    ∃ v : Fin 2 → ℂ, v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ U = P * Matrix.diagonal v := by
  let V := P⁻¹ * U
  have hv : P * V = U := by
    unfold V
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.one_mul]
  have comm : !![a,0;0,-a] * V = V * !![a,0;0,-a] := by
    have e : P * (!![a,0;0,-a] * V) = P * (V * !![a,0;0,-a]) := by
      rw [← Matrix.mul_assoc, ← hp, Matrix.mul_assoc, hv, hu, ← Matrix.mul_assoc P V, hv]
    have cancel (X Y : Matrix (Fin 2) (Fin 2) ℂ) (h : P * X = P * Y) : X = Y := by
      have t := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => P⁻¹ * M) h
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mul] using t
    exact cancel _ _ e
  have off (x : ℂ) (h : a * x = x * -a) : x = 0 := by
    apply (mul_eq_zero.mp (show (2 * a) * x = 0 by linear_combination h)).resolve_left
    exact mul_ne_zero (by norm_num) ha
  have e01 : V 0 1 = 0 := by
    apply off
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) comm
  have e10 : V 1 0 = 0 := by
    apply off
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) comm
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    linear_combination -e
  let v : Fin 2 → ℂ := fun i => V i i
  have diag : V = Matrix.diagonal v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, Matrix.diagonal, e01, e10]
  rw [diag] at hv
  rw [← hv, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hU
  refine ⟨v, ?_, ?_, hv.symm⟩
  · intro h
    simp [h] at hU
  · intro h
    simp [h] at hU

#print axioms firstCMFactor
end Q484.Crystal.NeroFirstCopy
