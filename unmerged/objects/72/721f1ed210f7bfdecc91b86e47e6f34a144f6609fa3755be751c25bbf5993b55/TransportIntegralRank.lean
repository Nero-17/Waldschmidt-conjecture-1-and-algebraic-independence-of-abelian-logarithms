import Mathlib
namespace Q484.Crystal
variable {k : Type*} [Field k]
theorem transport_integral_rank {K : Type*} [NormedField K] (A : Subring K)
    (mem : ∀ a : K, a ∈ A ↔ ‖a‖ ≤ 1)
    (ρ : A →+* k)
    (a : A) (ha : a ≠ 0) (b : A) (hb : ρ b = 0) : ∃ n : ℕ, a ∣ b^n := by
  have h : (a:K) ≠ 0 := fun e => ha (Subtype.ext e)
  have hsmall : ‖(b:K)‖ < 1 := by
    by_contra! hbig
    have nz : (b:K) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hbig)
    have hi : (b:K)⁻¹ ∈ A := by
      rw [mem,norm_inv]
      exact inv_le_one_of_one_le₀ hbig
    have hunit : b * (⟨_,hi⟩ : A) = 1 := Subtype.ext (mul_inv_cancel₀ nz)
    have hzero := congrArg ρ hunit
    rw [map_mul,hb,zero_mul,map_one] at hzero
    exact zero_ne_one hzero
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h) hsmall
  have hm : (b:K)^n / (a:K) ∈ A := by
    rw [mem,norm_div,norm_pow,div_le_iff₀ (norm_pos_iff.mpr h),one_mul]
    exact hn.le
  refine ⟨n,⟨_,hm⟩,Subtype.ext ?_⟩
  change (b:K)^n = (a:K)*((b:K)^n / (a:K))
  exact (mul_div_cancel₀ _ h).symm

#print axioms transport_integral_rank
end Q484.Crystal
