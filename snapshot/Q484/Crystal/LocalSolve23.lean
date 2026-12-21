import Q484.Crystal.LocalImage23

namespace Q484.Crystal

theorem localSolve23 {K : Type*} [Field K] (S : Subfield K)
    (Q : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (hdet : Q.det ≠ 0)
    (hQ : ∀ i j, Q i j ∈ S) (hy : ∀ i, Q.mulVec v i ∈ S) (j : Fin 2) :
    v j ∈ S := by
  have hd : Q.det ∈ S := by
    rw [Matrix.det_fin_two]
    exact S.sub_mem (S.mul_mem (hQ 0 0) (hQ 1 1)) (S.mul_mem (hQ 0 1) (hQ 1 0))
  fin_cases j
  · have h : v 0 = (Q 1 1 * Q.mulVec v 0 - Q 0 1 * Q.mulVec v 1) / Q.det := by
      apply (eq_div_iff hdet).2
      simp only [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    change v 0 ∈ S
    rw [h]
    exact S.div_mem (S.sub_mem (S.mul_mem (hQ 1 1) (hy 0))
      (S.mul_mem (hQ 0 1) (hy 1))) hd
  · have h : v 1 = (Q 0 0 * Q.mulVec v 1 - Q 1 0 * Q.mulVec v 0) / Q.det := by
      apply (eq_div_iff hdet).2
      simp only [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    change v 1 ∈ S
    rw [h]
    exact S.div_mem (S.sub_mem (S.mul_mem (hQ 0 0) (hy 1))
      (S.mul_mem (hQ 1 0) (hy 0))) hd

#print axioms localSolve23
end Q484.Crystal
