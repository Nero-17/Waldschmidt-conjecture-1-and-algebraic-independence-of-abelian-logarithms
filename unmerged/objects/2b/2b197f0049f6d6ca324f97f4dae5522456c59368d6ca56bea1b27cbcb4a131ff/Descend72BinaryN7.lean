import Q484.Crystal.TraceTangentChoice

namespace Q484.Crystal

theorem descend72BinaryN7 {k R : Type*} [Field k] [Ring R]
    (p : ℕ) [Fact p.Prime] [CharP k p] (τ : R →+* k)
    (α : R) (t n : ℤ) (quadratic : α^2 - (t : R)*α + (n : R) = 0)
    (disc : t^2 < 4*n) (nonScalar : ∀ z : ℤ, α ≠ (z : R)) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (m = 0 ∨ m = 1) ∧
      (∀ z : ℤ, α+(m : R) ≠ (z : R)) ∧
      τ ((t : R) - α + (m : R)) ≠ 0 ∧
      ((t : R) - α + (m : R)) * (α + (m : R)) = ((m^2+t*m+n : ℤ) : R) := by
  have choice : ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ τ ((t : R) - α + (m : R)) ≠ 0 := by
    by_cases h : τ ((t : R) - α) = 0
    · exact ⟨1,Or.inr rfl,by rw [Int.cast_one,map_add,h,map_one,zero_add]; exact one_ne_zero⟩
    · exact ⟨0,Or.inl rfl,by rwa [Int.cast_zero,add_zero]⟩
  obtain ⟨m,hs,hy⟩ := choice
  have hm : 0 < m^2+t*m+n := by nlinarith [sq_nonneg (2*m+t)]
  refine ⟨m,hm,hs,?_,?_,?_⟩
  · intro z eq
    apply nonScalar (z-m)
    rw [Int.cast_sub]
    exact eq_sub_of_add_eq eq
  · exact hy
  · have comm : (m : R) * α = α * (m : R) := (Int.cast_commute m α).eq
    have sq : (t : R)*α - α^2 = (n : R) := by
      have e := eq_neg_of_add_eq_zero_left quadratic
      rw [← neg_sub, e,neg_neg]
    push_cast
    rw [add_mul,sub_mul,mul_add,mul_add,mul_add,comm]
    rw [show (m : R) ^ 2 = (m : R) * (m : R) by rw [pow_two],← sq,pow_two]
    abel

#print axioms descend72BinaryN7
end Q484.Crystal

