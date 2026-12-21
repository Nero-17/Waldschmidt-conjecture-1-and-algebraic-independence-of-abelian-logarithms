import Q484.Crystal.ExceptionNeroModeMate
import Q484.Crystal.ExceptionNeroBettiPair

namespace Q484.Crystal
open Finset Matrix

/-- Contract a Betti word with one right column.  The two diagonal
characters cancel before any extension of the coefficient field. -/
theorem exceptionNeroBettiContract {K : Type} [Field K] {N : ℕ}
    (P : Matrix (Fin 2) (Fin 2) K) (hp : IsUnit P.det)
    (a b : K) (hab : P.det * (a*b) = 1)
    (A : Fin N → Matrix (Fin 2) (Fin 2) K)
    (u : NeroBalanced N) (col : Fin N → Fin 2) :
    let S := univ.filter fun j => u.val j = 0
    let T := univ.filter fun j => u.val j = 1
    let G := fun j => P * (!![a,0;0,b] * A j)
    ∑ r : Fin N → Fin 2, (P.det ^ T.card * (∏ j ∈ S, P⁻¹ 0 (r j)) *
      (∏ j ∈ T, P⁻¹ 1 (r j))) * ∏ j, G j (r j) (col j) =
      ∏ j, A j (u.val j) (col j) := by
  intro S T G
  have split (B : Fin N → Fin 2 → K) :
      (∏ j, B j (u.val j)) = (∏ j ∈ S, B j 0) * (∏ j ∈ T, B j 1) := by
    rw [← Finset.prod_fiberwise univ u.val (fun j => B j (u.val j)), Fin.prod_univ_two]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj => congrArg (B j) (Finset.mem_filter.mp hj).2)
      (Finset.prod_congr rfl fun j hj => congrArg (B j) (Finset.mem_filter.mp hj).2)
  have dual (r : Fin N → Fin 2) :
      P.det ^ T.card * (∏ j ∈ S, P⁻¹ 0 (r j)) * (∏ j ∈ T, P⁻¹ 1 (r j)) =
      P.det ^ T.card * ∏ j, P⁻¹ (u.val j) (r j) := by
    rw [mul_assoc,split (fun j i => P⁻¹ i (r j))]
  simp_rw [dual,mul_assoc]
  rw [← Finset.mul_sum]
  have contract : (∏ j, (P⁻¹ * G j) (u.val j) (col j)) =
      ∑ r : Fin N → Fin 2, (∏ j, P⁻¹ (u.val j) (r j)) * ∏ j, G j (r j) (col j) := by
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum (fun j i => P⁻¹ (u.val j) i * G j i (col j))]
    simp only [Finset.prod_mul_distrib]
  rw [← contract]
  have cancel (j) : P⁻¹ * G j = !![a,0;0,b] * A j := by
    rw [show G j = P * (!![a,0;0,b] * A j) from rfl,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hp,one_mul]
  simp_rw [cancel]
  rw [split (fun j i => (!![a,0;0,b] * A j) i (col j)),split (fun j i => A j i (col j))]
  have h : S.card = T.card := u.property
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,
    Finset.prod_mul_distrib,h]
  have hpow := congrArg (fun x : K => x ^ T.card) hab
  simp only [mul_pow,one_pow] at hpow
  linear_combination (∏ j ∈ S, A j 0 (col j)) * (∏ j ∈ T, A j 1 (col j)) * hpow

#print axioms exceptionNeroBettiContract
end Q484.Crystal
