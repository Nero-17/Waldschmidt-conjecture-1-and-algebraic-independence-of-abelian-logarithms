import Mathlib
open Polynomial
namespace Q484.JVAppMatrix
variable {n : ℕ}
noncomputable def V (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun r i => z i ^ r.val / (r.val.factorial : ℂ)
noncomputable def U (P : Fin n → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  fun i r => (r.val.factorial : ℂ) * (P i).coeff r.val

theorem inverse_pair (z : Fin n → ℂ) (P : Fin n → ℂ[X])
    (hd : ∀ i, (P i).natDegree < n)
    (he : ∀ i j, (P i).eval (z j) = if i = j then 1 else 0) :
    U P * V z = 1 ∧ V z * U P = 1 := by
  have huv : U P * V z = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← he i j]
    calc
      _ = ∑ r : Fin n, (P i).coeff r.val * z j ^ r.val := by
        apply Finset.sum_congr rfl
        intro r _
        change (r.val.factorial : ℂ) * (P i).coeff r.val *
          (z j ^ r.val / (r.val.factorial : ℂ)) = _
        have hf : (r.val.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r.val).ne'
        field_simp
      _ = ∑ k ∈ Finset.range n, (P i).coeff k * z j ^ k :=
        Fin.sum_univ_eq_sum_range (fun k => (P i).coeff k * z j ^ k) n
      _ = (P i).eval (z j) := by
        rw [Polynomial.eval_eq_sum_range]
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (hd i)))
        intro k _ hk
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show (P i).natDegree < k by omega), zero_mul]
  exact ⟨huv, mul_eq_one_comm.mp huv⟩
end Q484.JVAppMatrix
