import Q484.Crystal.ExceptionNeroPhysicalInsert
import Q484.Crystal.ExceptionFourPowersCoeff

namespace Q484.Crystal
open Polynomial
variable {K I Ω : Type} [Field K] [CharZero K] [DecidableEq I]

theorem exceptionNeroCoeffOfDiagonal (S : Submodule K (Ω → K)) (a b : I → Ω → K)
    (s : Finset I) (w : Ω → K)
    (diag : ∀ z : K, (∏ i ∈ s, (a i + z • b i)) * w ∈ S) (j : ℕ) :
    neroCoeff a b s j * w ∈ S := by
  let n := max s.card j
  refine fourLeakPowerCoeff S n (fun k => neroCoeff a b s k * w) ?_ j (le_max_right _ _)
  intro z
  have eq : (∑ k ∈ Finset.range (n+1), z^k • (neroCoeff a b s k * w)) =
      (∏ i ∈ s, (a i + z • b i)) * w := by
    funext x
    let f := ∏ i ∈ s, neroLine (a i x) (b i x)
    have deg : f.natDegree ≤ n := by
      refine le_trans ?_ (le_max_left s.card j)
      unfold f
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ s, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold neroLine
          exact (natDegree_add_le _ _).trans (max_le (by simp) (by
            simpa using (natDegree_C_mul_le (b i x) (X : K[X]))))
        _ = s.card := by simp
    have ev : (∑ k ∈ Finset.range (n+1), z^k * f.coeff k) = f.eval z := by
      have h := congrArg (fun P : K[X] => P.eval z) (Polynomial.as_sum_range_C_mul_X_pow f)
      simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
      calc
        _ = ∑ k ∈ Finset.range (f.natDegree+1), z^k * f.coeff k := by
          symm
          apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ deg))
          intro k _ hk
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
            simp only [Finset.mem_range] at hk
            omega), mul_zero]
        _ = f.eval z := by simpa only [mul_comm] using h.symm
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul,
      Finset.prod_apply, ← mul_assoc, ← Finset.sum_mul]
    change (∑ k ∈ Finset.range (n+1), z^k * f.coeff k) * w x = _
    rw [ev]
    simp only [f, neroLine, Polynomial.eval_prod, eval_add, eval_mul, eval_C, eval_X]
    simp only [mul_comm z]
  rw [eq]
  exact diag z

#print axioms exceptionNeroCoeffOfDiagonal
end Q484.Crystal

