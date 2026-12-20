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

theorem fourNeroRank (x : Fin (n+1) → K) (hx : Function.Injective x)
    (hb : ∀ j : Fin (n+1), (n.choose j.val : K) ≠ 0)
    (c : Fin (n+1) → Fin (n+1) → K)
    (h : ∀ z y : K, ∑ i : Fin (n+1), ∑ j : Fin (n+1),
      fourPeterEntry !![1,y;z,z*y] n i.val j.val * c i j = 0) :
    ∀ i j, c i j = 0 := by
  apply fourNeroRankPowers x hx hb c
  intro z y
  have eq (i j : Fin (n+1)) := fourPeterRank z y n i.val j.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  simpa only [eq] using h z y

#print axioms fourNeroRankPowers
#print axioms fourNeroRank

end Q484.Crystal
