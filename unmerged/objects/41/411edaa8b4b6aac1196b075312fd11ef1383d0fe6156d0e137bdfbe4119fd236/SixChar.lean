import Mathlib

namespace Q484.Unnumbered

/-- Two distinct matrix characters agree on a proper subgroup. Their
difference gives a nonzero annihilating matrix over the original ring. -/
theorem six_char {N : ℕ} [NeZero N] (H : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (hH : H ≠ ⊤) :
    ∃ a : Fin 3 × Fin 3 → ZMod N, a ≠ 0 ∧ ∀ x ∈ H, ∑ i, a i * x i = 0 := by
  classical
  let f (a : Fin 3 × Fin 3 → ZMod N) : H →+ ZMod N :=
    { toFun := fun x => ∑ i, a i * x.val i
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib] }
  let χ := fun a => (ZMod.stdAddChar (N := N)).compAddMonoidHom (f a)
  have hc : Fintype.card (AddChar H ℂ) < Fintype.card (Fin 3 × Fin 3 → ZMod N) := by
    rw [AddChar.card_eq]
    apply Fintype.card_lt_of_injective_not_surjective (fun x : H => x.val) Subtype.val_injective
    intro hs
    apply hH
    apply top_unique
    intro x _
    obtain ⟨z,rfl⟩ := hs x
    exact z.property
  obtain ⟨a,b,hab,hχ⟩ := Fintype.exists_ne_map_eq_of_card_lt χ hc
  refine ⟨a-b,sub_ne_zero.mpr hab,?_⟩
  intro x hx
  have he : ZMod.stdAddChar (f a ⟨x,hx⟩) = ZMod.stdAddChar (f b ⟨x,hx⟩) :=
    congrArg (fun c : AddChar H ℂ => c ⟨x,hx⟩) hχ
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply] at he
  have hh := ZMod.toCircle_injective (Subtype.ext he)
  simp only [Pi.sub_apply, sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hh

end Q484.Unnumbered

#print axioms Q484.Unnumbered.six_char
