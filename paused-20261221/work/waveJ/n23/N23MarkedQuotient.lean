import Q484.CrystalFull.LiftSomePlace

namespace Q484.CrystalFull

/-- Compare the closed-fibre identification with the prescribed one.
The degree bound is used only on the fixed locus of their discrepancy. -/
theorem n23_marked_quotient {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    {ℓ : ℕ} (hl : 5 ≤ ℓ) (i : Fin ℓ × Fin ℓ → E) (hi : Function.Injective i)
    (C : (Fin ℓ × Fin ℓ) ≃ (Fin ℓ × Fin ℓ))
    (f : E →+ D) (β : AddMonoid.End E) (h g : D ≃+ E)
    (quotient : ∀ x, h (f x) = β x) (matrix : ∀ x, β (i x) = i (C x))
    (marked : ∀ x, g (f (i (C.symm x))) = i x)
    (degree : h.symm.trans g ≠ AddEquiv.refl E →
      ∃ s : Finset E, s.card ≤ 4 ∧ ∀ x, (h.symm.trans g) x = x → x ∈ s) :
    g = h ∧ ∀ x, g (f x) = β x := by
  classical
  have prescribed (x) : h (f (i (C.symm x))) = i x := by
    rw [quotient, matrix, C.apply_symm_apply]
  have fixed (x) : (h.symm.trans g) (i x) = i x := by
    change g (h.symm (i x)) = i x
    have inv : h.symm (i x) = f (i (C.symm x)) := by
      exact (congrArg h.symm (prescribed x)).symm.trans (h.symm_apply_apply _)
    rw [inv, marked]
  have eq : h.symm.trans g = AddEquiv.refl E := by
    by_contra ne
    obtain ⟨s,small,mem⟩ := degree ne
    have sub : Finset.univ.image i ⊆ s := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact mem _ (fixed x)
    have bound := (Finset.card_le_card sub).trans small
    rw [Finset.card_image_of_injective _ hi] at bound
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at bound
    exact (show ¬ 25 ≤ 4 by decide) ((Nat.mul_le_mul hl hl).trans bound)
  have same : g = h := by
    ext x
    have e := DFunLike.congr_fun eq (h x)
    change g (h.symm (h x)) = h x at e
    rwa [h.symm_apply_apply] at e
  exact ⟨same, by rw [same]; exact quotient⟩

end Q484.CrystalFull
