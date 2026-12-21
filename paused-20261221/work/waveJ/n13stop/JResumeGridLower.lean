import N13Complex
import N13Relabel

namespace Q484.N13
open Filter

theorem complexStableWithRelabel
    {V U G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G] [Finite G]
    (T : U → Module.End ℂ V) (tests : Finset U) (W : ℕ → Submodule ℂ V)
    (determines : ∀ u, T u ∈ Submodule.span ℂ (T '' (tests : Set U)))
    (fixed : ∀ u ∈ tests, ∀ᶠ n in atTop, ∀ x ∈ W n, T u x ∈ W n)
    (S B : ℕ → Submodule ℂ V → AddSubgroup G) (g : ℕ → G ≃+ G)
    (w r Λ D : ℕ → ℕ)
    (levels : ∀ᶠ n in atTop, r n < w n ∧ D n ≤ Λ n ∧
      Λ n ^ (w n - r n) ∣ (S n (W n) ⊔ (B n (W n)).map (g n).symm.toAddMonoidHom).index) :
    ∀ᶠ n in atTop, (∀ u, ∀ x ∈ W n, T u x ∈ W n) ∧
      Λ n ^ (w n - r n) ≤ ((S n (W n)).map (g n).toAddMonoidHom ⊔ B n (W n)).index ∧
      D n ≤ ((S n (W n)).map (g n).toAddMonoidHom ⊔ B n (W n)).index := by
  filter_upwards [eventual_complex_stability T tests W determines fixed,
    levels] with n stable hn
  exact ⟨stable, Q484.N13Relabel.stopping_lower (S n (W n)) (B n (W n)) (g n)
    hn.1 hn.2.1 hn.2.2⟩

end Q484.N13
