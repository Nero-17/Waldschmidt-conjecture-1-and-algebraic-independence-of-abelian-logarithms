import Mathlib

namespace Q484.Signed.Direct

theorem finalJetExp_binom {K : Type*} [Field K] [CharZero K] (v w : K) (m : ℕ) :
    (v+w)^m/(m.factorial:K) = ∑ i ∈ Finset.Iic m,
      v^(m-i)/((m-i).factorial:K)*(w^i/(i.factorial:K)) := by
  have hr : Finset.range (m+1) = Finset.Iic m := by
    ext i
    simp [Nat.lt_succ_iff]
  rw [add_comm v w, add_pow, Finset.sum_div, hr]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : (m.choose i : K) * i.factorial * (m-i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_Iic.mp hi)
  have hm : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hi' : (i.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : ((m-i).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m-i)
  field_simp
  rw [← h]
  ring

#print axioms finalJetExp_binom
end Q484.Signed.Direct
