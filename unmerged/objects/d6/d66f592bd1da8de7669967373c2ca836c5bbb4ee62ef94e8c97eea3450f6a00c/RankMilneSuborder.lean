import Mathlib

namespace Q484.HeightFull

theorem rankMilneSuborder (R : Subring ℂ) (η : ℂ) (h : η ≠ star η)
    (hR : ∀ z ∈ R, ∃ a b : ℤ, z = (a : ℂ) + b * η) :
    (∀ z ∈ R, ∃ a : ℤ, z = (a : ℂ)) ∨
    ∃ ω ∈ R, ω ≠ star ω ∧ ∀ z ∈ R, ∃ a b : ℤ, z = (a : ℂ) + b * ω := by
  let H : AddSubgroup ℤ :=
    { carrier := {b | (b : ℂ) * η ∈ R}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change ((a+b : ℤ) : ℂ) * η ∈ R
        rw [Int.cast_add, add_mul]
        exact R.add_mem ha hb
      neg_mem' := by
        intro a ha
        change ((-a : ℤ) : ℂ) * η ∈ R
        rw [Int.cast_neg, neg_mul]
        exact R.neg_mem ha }
  obtain ⟨n,hn⟩ := H.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one
  rw [zsmul_one] at hn
  have span : ∀ z ∈ R, ∃ a b : ℤ, z = (a : ℂ) + b * ((n : ℂ) * η) := by
    intro z hz
    obtain ⟨a,b,rfl⟩ := hR z hz
    have hb : b ∈ H := by
      change (b : ℂ) * η ∈ R
      simpa only [add_sub_cancel_left] using R.sub_mem hz (intCast_mem R a)
    rw [← hn, Int.mem_zmultiples_iff] at hb
    obtain ⟨c,rfl⟩ := hb
    exact ⟨a,c,by rw [Int.cast_mul,mul_comm (n : ℂ),mul_assoc]⟩
  by_cases hn0 : n = 0
  · left
    intro z hz
    obtain ⟨a,b,hz'⟩ := span z hz
    exact ⟨a,by simpa [hn0] using hz'⟩
  · have hnR : n ∈ H := hn ▸ AddSubgroup.mem_zmultiples n
    refine Or.inr ⟨(n : ℂ) * η,hnR,?_,span⟩
    rw [star_mul,star_intCast,mul_comm (star η)]
    exact fun he => h (mul_left_cancel₀ (Int.cast_ne_zero.mpr hn0) he)

#print axioms rankMilneSuborder
end Q484.HeightFull
