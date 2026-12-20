import Q484.Crystal.ExceptionFourPeter

namespace Q484.Crystal

variable {K : Type} [Field K] {n : ℕ}

theorem fourNeroVand (x : Fin (n+1) → K) (hx : Function.Injective x)
    (c : Fin (n+1) → K) (h : ∀ z : K, ∑ i : Fin (n+1), z^i.val * c i = 0) :
    ∀ i, c i = 0 := by
  classical
  let D := Matrix.vandermonde x
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)))
  have hc : c = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext i
    exact h (x i)
  intro i
  exact congrFun hc i

theorem fourNeroRankPowers (x : Fin (n+1) → K) (hx : Function.Injective x)
    (hb : ∀ j : Fin (n+1), (n.choose j.val : K) ≠ 0)
    (c : Fin (n+1) → Fin (n+1) → K)
    (h : ∀ z y : K, ∑ i : Fin (n+1), ∑ j : Fin (n+1),
      z^i.val * (y^j.val * (n.choose j.val : K)) * c i j = 0) :
    ∀ i j, c i j = 0 := by
  intro i j
  have hi (y : K) : ∑ k : Fin (n+1), y^k.val * ((n.choose k.val : K) * c i k) = 0 := by
    apply fourNeroVand x hx (fun l => ∑ k : Fin (n+1), y^k.val * ((n.choose k.val : K) * c l k)) _ i
    intro z
    simpa only [Finset.mul_sum, mul_assoc] using h z y
  exact (mul_eq_zero.mp (fourNeroVand x hx (fun k => (n.choose k.val : K) * c i k)
    hi j)).resolve_left (hb j)

open Polynomial in
theorem fourNeroPeterRank (z y : K) (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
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

theorem fourNeroRank (x : Fin (n+1) → K) (hx : Function.Injective x)
    (hb : ∀ j : Fin (n+1), (n.choose j.val : K) ≠ 0)
    (c : Fin (n+1) → Fin (n+1) → K)
    (h : ∀ z y : K, ∑ i : Fin (n+1), ∑ j : Fin (n+1),
      fourPeterEntry !![1,y;z,z*y] n i.val j.val * c i j = 0) :
    ∀ i j, c i j = 0 := by
  apply fourNeroRankPowers x hx hb c
  intro z y
  have eq (i j : Fin (n+1)) := fourNeroPeterRank z y n i.val j.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  simpa only [eq] using h z y

#print axioms fourNeroRankPowers
#print axioms fourNeroRank

end Q484.Crystal

