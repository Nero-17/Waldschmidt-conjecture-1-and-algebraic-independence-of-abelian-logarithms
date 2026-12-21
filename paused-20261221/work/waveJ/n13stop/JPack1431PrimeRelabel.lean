import N13Prime
import N13Complex
import N13Relabel
namespace Q484.N13
open Filter

theorem simultaneous_prime_stability {G V U I : Type} [AddCommGroup G] [Finite G]
    [Finite I] [AddCommGroup V] [Module ℂ V]
    (T : U → Module.End ℂ V) (tests : Finset U) (W : ℕ → Submodule ℂ V)
    (determines : ∀ u, T u ∈ Submodule.span ℂ (T '' (tests : Set U)))
    (fixed : ∀ u ∈ tests, ∀ᶠ n in atTop, ∀ x ∈ W n, T u x ∈ W n)
    (primes : ℕ → Finset ℕ) (hprime : ∀ n, ∀ l ∈ primes n, Nat.Prime l)
    (S B : ℕ → Submodule ℂ V → AddSubgroup G) (g : I → ℕ → G ≃+ G)
    (hlocal : ∀ i, ∀ᶠ n in atTop, ∀ l ∈ primes n,
      l ∣ (S n (W n) ⊔ (B n (W n)).map (g i n).symm.toAddMonoidHom).index) :
    ∀ᶠ n in atTop, (∀ u, ∀ x ∈ W n, T u x ∈ W n) ∧ ∀ i,
      (∏ l ∈ primes n, l) ∣ ((S n (W n)).map (g i n).toAddMonoidHom ⊔ B n (W n)).index ∧
      (∏ l ∈ primes n, l) ≤ ((S n (W n)).map (g i n).toAddMonoidHom ⊔ B n (W n)).index := by
  have hall : ∀ᶠ n in atTop, ∀ i, ∀ l ∈ primes n,
      l ∣ (S n (W n) ⊔ (B n (W n)).map (g i n).symm.toAddMonoidHom).index :=
    Filter.eventually_all.mpr hlocal
  filter_upwards [eventual_complex_stability T tests W determines fixed, hall] with n hs hn
  refine ⟨hs, ?_⟩
  intro i
  rw [Q484.N13Relabel.transport_index]
  have hd := Q484.Stopping.n13PrimeIndex (primes n) (hprime n)
    (S n (W n) ⊔ (B n (W n)).map (g i n).symm.toAddMonoidHom) (hn i)
  exact ⟨hd, Nat.le_of_dvd AddSubgroup.index_pos hd⟩
end Q484.N13
