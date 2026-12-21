import N23MarkedQuotient

namespace Q484.CrystalFull

theorem n23_marked_equiv_exists
    {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    (f : E →+ D) (β : AddMonoid.End E)
    (hf : Function.Surjective f) (hk : f.ker = β.ker) (hb : Function.Surjective β) :
    ∃ h : D ≃+ E, ∀ x : E, h (f x) = β x := by
  classical
  have heq (x y : E) : f x = f y ↔ β x = β y := by
    calc
      f x = f y ↔ x - y ∈ f.ker := by rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      _ ↔ x - y ∈ β.ker := by rw [hk]
      _ ↔ β x = β y := by
        change β (x - y) = 0 ↔ β x = β y
        rw [map_sub, sub_eq_zero]
  let g : D → E := fun y => β (Classical.choose (hf y))
  have hg (x : E) : g (f x) = β x :=
    (heq _ _).mp (Classical.choose_spec (hf (f x)))
  have hadd (x y : D) : g (x + y) = g x + g y := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← map_add, hg, hg, hg, map_add]
  have hinj : Function.Injective g := by
    intro x y h
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [hg, hg] at h
    exact (heq a b).mpr h
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hb y
    exact ⟨f x, hg x⟩
  exact ⟨{ Equiv.ofBijective g ⟨hinj, hsurj⟩ with map_add' := hadd }, hg⟩

theorem n23_marked_from_kernel {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    {ℓ : ℕ} (hl : 5 ≤ ℓ) (i : Fin ℓ × Fin ℓ → E) (hi : Function.Injective i)
    (C : (Fin ℓ × Fin ℓ) ≃ (Fin ℓ × Fin ℓ))
    (f : E →+ D) (β : AddMonoid.End E) (g : D ≃+ E)
    (hf : Function.Surjective f) (hk : f.ker = β.ker) (hb : Function.Surjective β)
    (matrix : ∀ x, β (i x) = i (C x))
    (marked : ∀ x, g (f (i (C.symm x))) = i x)
    (degree : ∀ h : D ≃+ E, (∀ x, h (f x) = β x) → h.symm.trans g ≠ AddEquiv.refl E →
      ∃ s : Finset E, s.card ≤ 4 ∧ ∀ x, (h.symm.trans g) x = x → x ∈ s) :
    ∀ x, g (f x) = β x := by
  obtain ⟨h, hh⟩ := n23_marked_equiv_exists f β hf hk hb
  exact (n23_marked_quotient hl i hi C f β h g hh matrix marked (degree h hh)).2

end Q484.CrystalFull

