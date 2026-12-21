import JPackN28
namespace Q484.N28
variable {K : Type*} [NormedField K]

theorem longUnitChange
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (x : K) (hx : ‖x‖ ≤ 1)
    (u r s t a : K) (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1)
    (hunit : ‖longDisc u a‖ = 1) :
    (∀ i, ‖longCoeff (u * (1 - 2*x)) r s t a i‖ ≤ 1) ∧
    ‖longDisc (u * (1 - 2*x)) a‖ = 1 := by
  have hs : ‖(2 : K) * x‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hx) hp
  have hu : ‖1 - (2 : K) * x‖ = 1 := by
    apply le_antisymm
    · rw [sub_eq_add_neg]
      apply (ultra _ _).trans
      rw [norm_one,norm_neg]
      exact max_le le_rfl hs.le
    · have h := ultra (1 - (2 : K)*x) (2*x)
      rw [sub_add_cancel,norm_one] at h
      exact (le_max_iff.mp h).resolve_right (not_le.mpr hs)
  constructor
  · intro i
    have hi := hint i
    fin_cases i <;> simpa [longCoeff,norm_div,norm_pow,norm_mul,hu] using hi
  · simpa [longDisc,norm_div,norm_pow,norm_mul,hu] using hunit

end Q484.N28
