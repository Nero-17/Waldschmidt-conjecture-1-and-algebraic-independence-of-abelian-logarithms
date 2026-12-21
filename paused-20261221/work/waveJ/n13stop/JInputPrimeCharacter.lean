import JPack1431PrimeRelabel
namespace Q484.N13
open Filter

theorem prime_index_of_nonzero_character {G : Type} [AddCommGroup G]
    {p : ℕ} [Fact p.Prime] (S B : AddSubgroup G) (g : G ≃+ G)
    (f : G →+ ZMod p) (hne : ∃ x, f x ≠ 0)
    (hS : ∀ x ∈ S, f x = 0) (hB : ∀ x ∈ B, f (g.symm x) = 0) :
    p ∣ (S ⊔ B.map g.symm.toAddMonoidHom).index := by
  obtain ⟨x,hx⟩ := hne
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y / f x).val • x, ?_⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hx]
  have hle : S ⊔ B.map g.symm.toAddMonoidHom ≤ f.ker := by
    refine sup_le ?_ ?_
    · intro t ht
      exact hS t ht
    · rintro _ ⟨t,ht,rfl⟩
      exact hB t ht
  have hker : f.ker.index = p := by
    calc
      _ = Nat.card (ZMod p) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv
      _ = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hd := AddSubgroup.index_dvd_of_le hle
  rwa [hker] at hd

theorem simultaneous_character_stability {G V U I : Type} [AddCommGroup G] [Finite G]
    [Finite I] [AddCommGroup V] [Module ℂ V]
    (T : U → Module.End ℂ V) (tests : Finset U) (W : ℕ → Submodule ℂ V)
    (determines : ∀ u, T u ∈ Submodule.span ℂ (T '' (tests : Set U)))
    (fixed : ∀ u ∈ tests, ∀ᶠ n in atTop, ∀ x ∈ W n, T u x ∈ W n)
    (primes : ℕ → Finset ℕ) (hprime : ∀ n, ∀ l ∈ primes n, Nat.Prime l)
    (S B : ℕ → Submodule ℂ V → AddSubgroup G) (g : I → ℕ → G ≃+ G)
    (hlocal : ∀ i, ∀ᶠ n in atTop, ∀ l ∈ primes n,
      ∃ f : G →+ ZMod l, (∃ x, f x ≠ 0) ∧
      (∀ x ∈ S n (W n), f x = 0) ∧ (∀ x ∈ B n (W n), f ((g i n).symm x) = 0)) :
    ∀ᶠ n in atTop, (∀ u, ∀ x ∈ W n, T u x ∈ W n) ∧ ∀ i,
      (∏ l ∈ primes n, l) ∣ ((S n (W n)).map (g i n).toAddMonoidHom ⊔ B n (W n)).index ∧
      (∏ l ∈ primes n, l) ≤ ((S n (W n)).map (g i n).toAddMonoidHom ⊔ B n (W n)).index := by
  apply simultaneous_prime_stability T tests W determines fixed primes hprime S B g
  intro i
  filter_upwards [hlocal i] with n hn
  intro l hl
  letI : Fact l.Prime := ⟨hprime n l hl⟩
  obtain ⟨f,hne,hS,hB⟩ := hn l hl
  exact prime_index_of_nonzero_character (S n (W n)) (B n (W n)) (g i n) f hne hS hB
end Q484.N13
