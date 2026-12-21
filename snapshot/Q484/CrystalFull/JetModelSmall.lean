import Q484.HeightFull.HenselChar

namespace Q484.CrystalFull
open IsLocalRing Q484.Height

theorem jetModelSmall (R : Type*) [CommRing R] [IsLocalRing R] {ℓ n : ℕ}
    [CharP (ResidueField (PowerSeries R)) ℓ] (hp : ℓ.Prime) (hn : 0 < n) (h : ¬ ℓ ∣ n) :
    ∃ m : ℕ, m.Prime ∧ n < m ∧ ℓ < m ∧ Odd m ∧ 1 < m ∧ m.Coprime n ∧
      ∃ N : ℕ, N = n*m*(if ℓ = 3 then 4 else 3) ∧ n*m ∣ N ∧ (¬ ℓ ∣ N) ∧
        IsUnit (N : PowerSeries R) ∧ IsUnit ((n*m : ℕ) : PowerSeries R) ∧
        ((3 ∣ N ∧ IsUnit (3 : PowerSeries R)) ∨
         (4 ∣ N ∧ IsUnit (4 : PowerSeries R) ∧ IsUnit (2 : PowerSeries R))) := by
  obtain ⟨m, hm, pm⟩ := Nat.exists_infinite_primes (n + ℓ + 3)
  have lm : ℓ < m := by omega
  have cop : m.Coprime n := pm.coprime_iff_not_dvd.mpr fun d => by
    have := Nat.le_of_dvd hn d
    omega
  have nm : ¬ ℓ ∣ n*m := fun d =>
    lm.ne ((Nat.prime_dvd_prime_iff_eq hp pm).mp ((hp.dvd_mul.mp d).resolve_left h))
  have un : IsUnit ((n*m : ℕ) : PowerSeries R) := residue_prime_to_isUnit nm
  refine ⟨m, pm, by omega, lm, pm.odd_of_ne_two (by omega), pm.one_lt, cop, ?_⟩
  by_cases e : ℓ = 3
  · have u4 : ¬ ℓ ∣ 4 := by rw [e]; norm_num
    have u2 : ¬ ℓ ∣ 2 := by rw [e]; norm_num
    have nd : ¬ ℓ ∣ n*m*4 := fun d => u4 ((hp.dvd_mul.mp d).resolve_left nm)
    refine ⟨n*m*4, by rw [if_pos e], dvd_mul_right _ _, nd, residue_prime_to_isUnit nd,
      un, Or.inr ⟨dvd_mul_left _ _, ?_, ?_⟩⟩
    · simpa using (residue_prime_to_isUnit (R := PowerSeries R) u4)
    · simpa using (residue_prime_to_isUnit (R := PowerSeries R) u2)
  · have u3 : ¬ ℓ ∣ 3 := fun d => e ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)
    have nd : ¬ ℓ ∣ n*m*3 := fun d => u3 ((hp.dvd_mul.mp d).resolve_left nm)
    refine ⟨n*m*3, by rw [if_neg e], dvd_mul_right _ _, nd, residue_prime_to_isUnit nd,
      un, Or.inl ⟨dvd_mul_left _ _, ?_⟩⟩
    simpa using (residue_prime_to_isUnit (R := PowerSeries R) u3)

theorem jetModelSmall_card {R G : Type*} [CommRing R] [AddCommGroup G] {N : ℕ}
    (small : (3 ∣ N ∧ IsUnit (3 : PowerSeries R)) ∨
      (4 ∣ N ∧ IsUnit (4 : PowerSeries R) ∧ IsUnit (2 : PowerSeries R)))
    (card : ∀ d : ℕ, d ∣ N → Nat.card {P : G // d • P = 0} = d^2) :
    (3 ∣ N ∧ IsUnit (3 : PowerSeries R) ∧ Nat.card {P : G // (3 : ℕ) • P = 0} = 3^2) ∨
    (4 ∣ N ∧ IsUnit (4 : PowerSeries R) ∧ Nat.card {P : G // (4 : ℕ) • P = 0} = 4^2 ∧
      Nat.card {P : G // (2 : ℕ) • P = 0} = 2^2) := by
  rcases small with ⟨d, u⟩ | ⟨d, u, _⟩
  · exact Or.inl ⟨d, u, card 3 d⟩
  · exact Or.inr ⟨d, u, card 4 d, card 2 (dvd_trans (by norm_num : 2 ∣ (4 : ℕ)) d)⟩

end Q484.CrystalFull
