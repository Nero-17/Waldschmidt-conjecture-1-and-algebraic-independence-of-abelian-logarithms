import Q484.Crystal.ExceptionFourPeter

namespace Q484.Crystal
open Polynomial

/-- Right translation acts on the whole column. The right word weight is
the row index of the translating matrix, and the original column stays fixed. -/
theorem exceptionNeroColumnEntry {K : Type} [Field K]
    (g M : Matrix (Fin 2) (Fin 2) K) (ℓ : (Fin 2 → K) →ₗ[K] K) (t k : ℕ) :
    ((C (ℓ (fun r => (g*M) r 0)) + C (ℓ (fun r => (g*M) r 1)) * X)^t).coeff k =
      ∑ j : Fin (t+1), fourPeterEntry M t j.val k *
        ((t.choose j.val : K) * ℓ (fun r => g r 0)^(t-j.val) * ℓ (fun r => g r 1)^j.val) := by
  let a := ℓ (fun r => g r 0)
  let b := ℓ (fun r => g r 1)
  let P := C (M 0 0) + C (M 0 1) * X
  let Q := C (M 1 0) + C (M 1 1) * X
  have col (i : Fin 2) : ℓ (fun r => (g*M) r i) = M 0 i * a + M 1 i * b := by
    have e : (fun r => (g*M) r i) =
        M 0 i • (fun r => g r 0) + M 1 i • (fun r => g r 1) := by
      funext r
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have eq : C (ℓ (fun r => (g*M) r 0)) + C (ℓ (fun r => (g*M) r 1)) * X =
      C b * Q + C a * P := by
    rw [col, col]
    simp only [P, Q, map_add, map_mul]
    ring
  rw [eq, add_pow, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro j _
  have factor : (C b * Q)^j.val * (C a * P)^(t-j.val) * (t.choose j.val : K[X]) =
      C ((t.choose j.val : K) * a^(t-j.val) * b^j.val) * (P^(t-j.val) * Q^j.val) := by
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [factor, coeff_C_mul, mul_comm]
  rfl

#print axioms exceptionNeroColumnEntry
end Q484.Crystal
