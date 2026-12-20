import Mathlib

namespace Q484.Crystal
variable {K : Type} [Field K] [CharZero K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

private theorem originRow (A J : M₂) (z : K) (hz : z ^ 2 = -3)
    (sq : A * A = (-3 : K) • (1 : M₂)) (anti : J * A = -(A * J))
    (jsq : J * J = -1) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ i, v 0 * A 0 i + v 1 * A 1 i = z * v i := by
  have nz : A + z • (1 : M₂) ≠ 0 := by
    intro h
    have ha := eq_neg_of_add_eq_zero_left h
    rw [ha, mul_neg, Matrix.mul_smul, mul_one, neg_mul, Matrix.smul_mul,
      one_mul, neg_neg] at anti
    have hJ : J = 0 := by
      have h2 : (2 * z) • J = 0 := by
        rw [mul_smul, two_smul, ← neg_eq_iff_add_eq_zero]
        exact anti
      exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num)
        (by intro h0; rw [h0] at hz; norm_num at hz))
    rw [hJ, zero_mul] at jsq
    exact neg_ne_zero.mpr one_ne_zero jsq.symm
  let R := A + z • (1 : M₂)
  have hR : R * A = z • R := by
    dsimp only [R]
    rw [add_mul, sq, Matrix.smul_mul, one_mul, smul_add, smul_smul, ← pow_two z, hz, add_comm]
  have ex : ∃ r, R r ≠ 0 := by
    by_contra! h
    apply nz
    exact Matrix.ext fun i j => congrFun (h i) j
  obtain ⟨r, hr⟩ := ex
  refine ⟨R r, hr, fun i => ?_⟩
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun T : M₂ => T r i) hR

theorem exceptionEigenOriginN6 (A J : M₂) (z : K) (hz : z ^ 2 = -3)
    (sq : A * A = (-3 : K) • (1 : M₂)) (anti : J * A = -(A * J))
    (jsq : J * J = -1) :
    ∃ B : M₂, B.det = 1 ∧ B * A = !![z,0;0,-z] * B := by
  obtain ⟨v,hv,ev⟩ := originRow A J z hz sq anti jsq
  obtain ⟨w,hw,ew⟩ := originRow A J (-z) (by rw [neg_sq,hz]) sq anti jsq
  have hn : 2 * z ≠ 0 := mul_ne_zero (by norm_num) (by intro h; rw [h] at hz; norm_num at hz)
  let R : M₂ := !![v 0,v 1;w 0,w 1]
  have hdet : R.det ≠ 0 := by
    intro hd
    rw [Matrix.det_fin_two] at hd
    change v 0 * w 1 - v 1 * w 0 = 0 at hd
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    have hp : (2 * z) * (v i * w j) ≠ 0 := mul_ne_zero hn (mul_ne_zero hi hj)
    apply hp
    have move (a b : Fin 2) : w a * v b = v a * w b := by
      fin_cases a <;> fin_cases b
      · exact mul_comm _ _
      · change w 0 * v 1 = v 0 * w 1
        linear_combination -hd
      · change w 1 * v 0 = v 1 * w 0
        linear_combination hd
      · exact mul_comm _ _
    have h : w j * (v 0 * A 0 i + v 1 * A 1 i) = v j * (w 0 * A 0 i + w 1 * A 1 i) := by
      simp only [mul_add, ← mul_assoc, move j 0, move j 1]
    rw [ev, ew] at h
    linear_combination h + z * move j i
  have he : R * A = !![z,0;0,-z] * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, ev, ew]
  refine ⟨!![R.det⁻¹,0;0,1] * R, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_fin_two]
    simp [hdet]
  · rw [mul_assoc, he, ← mul_assoc, ← mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

#print axioms exceptionEigenOriginN6
end Q484.Crystal


