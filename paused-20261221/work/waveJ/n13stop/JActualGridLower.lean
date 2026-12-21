import JResumeGridLower

namespace Q484.N13
open Filter

theorem actualStableWithRelabel
    {V U G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G] [Finite G]
    (T : U → Module.End ℂ V) (tests : Finset U) (W : ℕ → Submodule ℂ V)
    (determines : ∀ u, T u ∈ Submodule.span ℂ (T '' (tests : Set U)))
    (fixed : ∀ u ∈ tests, ∀ᶠ n in atTop, ∀ x ∈ W n, T u x ∈ W n)
    (S B : ℕ → Submodule ℂ V → AddSubgroup G) (g : ℕ → G ≃+ G)
    (w r Λ D : ℕ → ℕ)
    (levels : ∀ᶠ n in atTop, r n < w n ∧ D n ≤ Λ n ∧
      0 < Λ n ∧ Λ n ^ w n ∣ Λ n ^ r n * (S n (W n) ⊔ (B n (W n)).map (g n).symm.toAddMonoidHom).index) :
    ∀ᶠ n in atTop, (∀ u, ∀ x ∈ W n, T u x ∈ W n) ∧
      Λ n ^ (w n - r n) ≤ ((S n (W n)).map (g n).toAddMonoidHom ⊔ B n (W n)).index ∧
      D n ≤ ((S n (W n)).map (g n).toAddMonoidHom ⊔ B n (W n)).index := by
  apply complexStableWithRelabel T tests W determines fixed S B g w r Λ D
  filter_upwards [levels] with n hn
  refine ⟨hn.1, hn.2.1, ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hn.2.2.1 (r n))
  rw [← pow_add, Nat.add_sub_of_le hn.1.le]
  exact hn.2.2.2

end Q484.N13
