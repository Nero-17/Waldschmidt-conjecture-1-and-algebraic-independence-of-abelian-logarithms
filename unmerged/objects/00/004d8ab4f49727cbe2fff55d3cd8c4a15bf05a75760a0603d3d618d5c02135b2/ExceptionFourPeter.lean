import Mathlib
namespace Q484.Crystal
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def fourPeterEntry {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (n i j : ℕ) : R :=
  (((C (M 0 0) + C (M 0 1) * X)^(n-i)) *
   ((C (M 1 0) + C (M 1 1) * X)^i)).coeff j

theorem fourPeterMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) (n i j : ℕ) :
    f (fourPeterEntry M n i j) = fourPeterEntry (M.map f) n i j := by
  unfold fourPeterEntry
  rw [← Polynomial.coeff_map]
  simp

theorem fourPeterScale (M : Matrix (Fin 2) (Fin 2) K) (t : K) (n i j : ℕ) (hi : i ≤ n) :
    fourPeterEntry (t • M) n i j = t^n * fourPeterEntry M n i j := by
  have row (r : Fin 2) : C (t*M r 0) + C (t*M r 1)*X =
      C t * (C (M r 0)+C (M r 1)*X) := by rw [map_mul,map_mul]; ring
  simp only [fourPeterEntry, Matrix.smul_apply,smul_eq_mul,row,mul_pow]
  rw [mul_mul_mul_comm, ← pow_add,Nat.sub_add_cancel hi, ← map_pow,coeff_C_mul]

theorem fourPeterRank (z y : K) (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    fourPeterEntry !![1,y;z,z*y] n i j = z^i * (y^j * (n.choose j : K)) := by
  have h : C z + C (z*y) * X = C z * (1+C y*X) := by rw [map_mul]; ring
  change ((C (1:K)+C y*X)^(n-i)*(C z+C (z*y)*X)^i).coeff j = _
  rw [map_one,h]
  rw [mul_pow,mul_left_comm,← pow_add,Nat.sub_add_cancel hi,← map_pow,coeff_C_mul]
  congr 1
  rw [add_comm,add_pow,finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [mul_pow,one_pow,mul_one, mul_right_comm, ← map_pow,
      ← map_natCast (C : K →+* K[X]), ← map_mul, coeff_C_mul_X_pow]
    simp
  · intro k _ hk
    rw [mul_pow,one_pow,mul_one, mul_right_comm, ← map_pow,
      ← map_natCast (C : K →+* K[X]), ← map_mul, coeff_C_mul_X_pow]
    simp [hk,Ne.symm hk]

#print axioms fourPeterMap
#print axioms fourPeterScale
#print axioms fourPeterRank
end
end Q484.Crystal

