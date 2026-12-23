import Q484Recovery141Cond
import Q484Recovery146Cond

namespace Q484.Native1421
open MvPolynomial Finset
variable {K : Type} [Field K] [CharZero K]
set_option maxHeartbeats 1000000

theorem n17HPInnerPartial (g₂ : K) (n : ℕ) :
    pderiv (2 : Fin 3) (hpInner146 g₂ n) = if n = 1 then -1 else 0 := by
  obtain ⟨_,_,hb,_,_,hd⟩ := recovery141Cond g₂
  match n with
  | 0 => simp [hpInner146]
  | 1 => simp [hpInner146,hb]
  | n+2 =>
    rw [hpInner146, MvPolynomial.smul_eq_C_mul, pderiv_mul,pderiv_C,map_neg,hd]
    simp

/- Q484Recovery141 在对 1944–1954 式指数因子作 t 向求导时调用
   n17HPInnerTDirection。E 是 Q484Recovery146 须构造的指数多项式系数，
   其常数项 h0 和递推 hrec 在原件回接时由该构造提供并消去。
   第一个等式中的 hpInner146 与 recovery141Cond 已在上方直接调用。 -/
theorem n17HPInnerTDirection (g₂ : K) (E : ℕ → MvPolynomial (Fin 3) K)
    (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, C ((n : K)+1) * E (n+1) =
      ∑ i ∈ range (n+1), C ((i : K)+1) * (hpInner146 g₂ (i+1) * E (n-i))) :
    (∀ n, pderiv (2 : Fin 3) (hpInner146 g₂ n) = if n = 1 then -1 else 0) ∧
    pderiv (2 : Fin 3) (E 0) = 0 ∧
    ∀ n, pderiv (2 : Fin 3) (E (n+1)) = -E n := by
  have dz : pderiv (2 : Fin 3) (E 0) = 0 := by rw [h0,pderiv_one]
  refine ⟨n17HPInnerPartial g₂,dz,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : (n : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hc : (C ((n : K)+1) : MvPolynomial (Fin 3) K) ≠ 0 := by
      intro h
      exact hn (C_injective _ _ (h.trans (map_zero C).symm))
    apply mul_left_cancel₀ hc
    have hd := congrArg (pderiv (2 : Fin 3) (R := K)) (hrec n)
    simp only [map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,mul_add,
      Finset.sum_add_distrib] at hd
    rw [hd]
    have first : (∑ i ∈ range (n+1), C ((i : K)+1) *
        (pderiv (2 : Fin 3) (hpInner146 g₂ (i+1)) * E (n-i))) = -E n := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
      · simp [n17HPInnerPartial]
      · intro i _ hi
        rw [n17HPInnerPartial,if_neg (by omega),zero_mul,mul_zero]
    rw [first]
    cases n with
    | zero => simp [dz]
    | succ n =>
      have second : (∑ i ∈ range (n+1+1), C ((i : K)+1) *
          (hpInner146 g₂ (i+1) * pderiv (2 : Fin 3) (E (n+1-i)))) =
          -(C ((n : K)+1) * E (n+1)) := by
        rw [Finset.sum_range_succ, Nat.sub_self,dz,mul_zero,mul_zero,add_zero,
          hrec n,← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have le := Finset.mem_range.mp hi
        rw [show n+1-i = (n-i)+1 by omega,ih (n-i) (by omega),mul_neg,mul_neg]
      rw [second]
      simp only [Nat.cast_succ,map_add,map_one]
      ring

#print axioms n17HPInnerPartial
#print axioms n17HPInnerTDirection
end Q484.Native1421
