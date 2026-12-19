import Mathlib

namespace Q484.HeightFull

/-- A symmetric odd error, constant in the first variable away from its
two exceptional cosets, vanishes on the whole domain. -/
theorem vectorChordConstant (Λ : AddSubgroup ℂ)
    (f : ℂ → ℂ → ℂ)
    (symm : ∀ z w, z ∉ Λ → w ∉ Λ → z + w ∉ Λ → f z w = f w z)
    (odd : ∀ z w, z ∉ Λ → w ∉ Λ → z + w ∉ Λ → f (-z) (-w) = -f z w)
    (slice : ∀ w, w ∉ Λ → ∃ c : ℂ, ∀ z, z ∉ Λ → z + w ∉ Λ → f z w = c)
    (z w : ℂ) (hz : z ∉ Λ) (hw : w ∉ Λ) (hzw : z + w ∉ Λ) : f z w = 0 := by
  have hneg : ∀ a : ℂ, a ∉ Λ → -a ∉ Λ := fun _ ha h => ha (Λ.neg_mem_iff.mp h)
  have avoid : ∃ u : ℂ, u ∉ Λ ∧ w + u ∉ Λ ∧ -w + u ∉ Λ := by
    by_cases h : w + w/2 ∈ Λ
    · refine ⟨w/3,fun a => hw ?_,fun a => hw ?_,fun a => hw ?_⟩
      · convert Λ.nsmul_mem a 3 using 1
        push_cast [nsmul_eq_mul]
        ring
      · convert Λ.sub_mem (Λ.nsmul_mem h 6) (Λ.nsmul_mem a 6) using 1
        push_cast [nsmul_eq_mul]
        ring
      · convert Λ.add_mem (Λ.nsmul_mem h 2) (Λ.nsmul_mem a 3) using 1
        push_cast [nsmul_eq_mul]
        ring
    · refine ⟨w/2,fun a => hw ?_,h,fun a => hw ?_⟩
      · convert Λ.add_mem a a using 1
        ring
      · convert Λ.neg_mem (Λ.add_mem a a) using 1
        ring
  obtain ⟨u,hu,hwu,hnwu⟩ := avoid
  obtain ⟨_,hc⟩ := slice w hw
  obtain ⟨_,hd⟩ := slice (-w) (hneg _ hw)
  obtain ⟨_,he⟩ := slice u hu
  have h : f z w = -f z w := calc
    f z w = f u w := (hc z hz hzw).trans (hc u hu (by rwa [add_comm])).symm
    _ = f w u := (symm w u hw hu hwu).symm
    _ = f (-w) u := (he w hw hwu).trans (he (-w) (hneg _ hw) hnwu).symm
    _ = f u (-w) := symm _ _ (hneg _ hw) hu hnwu
    _ = f (-z) (-w) := (hd u hu (by rwa [add_comm])).trans
      (hd (-z) (hneg _ hz) (by rw [← neg_add]; exact hneg _ hzw)).symm
    _ = -f z w := odd z w hz hw hzw
  exact (mul_eq_zero.mp (show (2 : ℂ) * f z w = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left (by norm_num)

#print axioms vectorChordConstant
end Q484.HeightFull
