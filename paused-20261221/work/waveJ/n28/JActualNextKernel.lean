import JActualQuotient

namespace Q484.CrystalFull

theorem n23_recover_from_canonical_quotient {E : Type*} [AddCommGroup E]
    (α β : AddMonoid.End E) (m : ℤ) (hb : Function.Surjective β)
    (hβ : ∀ x, β x = α x + m • x) :
    ∃ h : (E ⧸ β.ker) ≃+ E, ∀ x : E, h (QuotientAddGroup.mk' β.ker x) - m • x = α x := by
  obtain ⟨h,hh⟩ := n23_marked_equiv_exists (QuotientAddGroup.mk' β.ker) β
    (QuotientAddGroup.mk'_surjective _) (QuotientAddGroup.ker_mk' _) hb
  refine ⟨h, fun x => ?_⟩
  rw [hh, hβ, add_sub_cancel_right]

end Q484.CrystalFull
