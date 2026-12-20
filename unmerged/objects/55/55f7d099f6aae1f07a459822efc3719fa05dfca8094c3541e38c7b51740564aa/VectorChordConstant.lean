import Mathlib

namespace Q484.HeightFull

/-- A symmetric odd error, constant in the first variable away from its
two exceptional cosets, vanishes on the whole domain. -/
theorem vectorChordConstant (Λ : AddSubgroup ℂ) (hΛ : (Λ : Set ℂ).Countable)
    (f : ℂ → ℂ → ℂ)
    (symm : ∀ z w, z ∉ Λ → w ∉ Λ → z + w ∉ Λ → f z w = f w z)
    (odd : ∀ z w, z ∉ Λ → w ∉ Λ → z + w ∉ Λ → f (-z) (-w) = -f z w)
    (slice : ∀ w, w ∉ Λ → ∃ c : ℂ, ∀ z, z ∉ Λ → z + w ∉ Λ → f z w = c)
    (z w : ℂ) (hz : z ∉ Λ) (hw : w ∉ Λ) (hzw : z + w ∉ Λ) : f z w = 0 := by
  have hneg : ∀ a : ℂ, a ∉ Λ → -a ∉ Λ := fun _ ha h => ha (Λ.neg_mem_iff.mp h)
  have hbad : {u : ℂ | u ∈ Λ ∨ w + u ∈ Λ ∨ -w + u ∈ Λ}.Countable :=
    hΛ.union ((hΛ.preimage (add_right_injective w)).union
      (hΛ.preimage (add_right_injective (-w))))
  obtain ⟨u,hu⟩ := Set.nonempty_compl.mpr hbad.ne_univ
  change ¬(u ∈ Λ ∨ w + u ∈ Λ ∨ -w + u ∈ Λ) at hu
  obtain ⟨hu,hh⟩ := not_or.mp hu
  obtain ⟨hwu,hnwu⟩ := not_or.mp hh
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
