import JPack1431PrimeRelabel
namespace Q484.N13
open Filter

def n13LabelAction {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (label : G ≃+ H) (σ : H ≃+ H) : G ≃+ G :=
  (label.trans σ).trans label.symm

theorem n13LabelCompatibility {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (label : G ≃+ H) (σ : H ≃+ H) (x : G) :
    label (n13LabelAction label σ x) = σ (label x) ∧
    label ((n13LabelAction label σ).symm x) = σ.symm (label x) := by
  exact ⟨label.apply_symm_apply _, label.apply_symm_apply _⟩

theorem n13GaloisStability {G H V U I : Type} [AddCommGroup H] [AddCommGroup G] [Finite G]
    [Finite I] [AddCommGroup V] [Module ℂ V]
    (T : U → Module.End ℂ V) (tests : Finset U) (W : ℕ → Submodule ℂ V)
    (determines : ∀ u, T u ∈ Submodule.span ℂ (T '' (tests : Set U)))
    (fixed : ∀ u ∈ tests, ∀ᶠ n in atTop, ∀ x ∈ W n, T u x ∈ W n)
    (primes : ℕ → Finset ℕ) (hprime : ∀ n, ∀ l ∈ primes n, Nat.Prime l)
    (S B : ℕ → Submodule ℂ V → AddSubgroup G) (label : ℕ → G ≃+ H)
    (σ : I → ℕ → H ≃+ H)
    (hlocal : ∀ i, ∀ᶠ n in atTop, ∀ l ∈ primes n,
      l ∣ (S n (W n) ⊔ (B n (W n)).map (n13LabelAction (label n) (σ i n)).symm.toAddMonoidHom).index) :
    ∀ᶠ n in atTop, (∀ u, ∀ x ∈ W n, T u x ∈ W n) ∧ ∀ i,
      (∏ l ∈ primes n, l) ∣ ((S n (W n)).map (n13LabelAction (label n) (σ i n)).toAddMonoidHom ⊔ B n (W n)).index ∧
      (∏ l ∈ primes n, l) ≤ ((S n (W n)).map (n13LabelAction (label n) (σ i n)).toAddMonoidHom ⊔ B n (W n)).index := by
  exact simultaneous_prime_stability T tests W determines fixed primes hprime S B
    (fun i n => n13LabelAction (label n) (σ i n)) hlocal
end Q484.N13
