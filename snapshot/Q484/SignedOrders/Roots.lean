import Mathlib

namespace Q484.Signed

theorem signed_discriminant {p : ℕ} [Fact p.Prime] {a : ℤ}
    (hp : p ≠ 2) (ha : (p : ℤ) ∣ a) : a ^ 2 ≠ 4 * (p : ℤ) := by
  have prime : p.Prime := Fact.out
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast prime.ne_zero
  obtain ⟨b, rfl⟩ := ha
  intro h
  have hd : (p : ℤ) ∣ 4 := by
    refine ⟨b ^ 2, mul_left_cancel₀ hn ?_⟩
    linear_combination -h
  have hd' : p ∣ (2 : ℕ) * 2 := by
    change p ∣ 4
    exact_mod_cast hd
  have htwo : p ∣ 2 := (prime.dvd_mul.mp hd').elim id id
  exact hp (le_antisymm (Nat.le_of_dvd (by decide) htwo) prime.two_le)

theorem signed_roots (K L : Type*) [Field K] [Field L] [CharZero L]
    [Algebra K L] [IsAlgClosed L] {p : ℕ} [Fact p.Prime] {a : ℤ}
    (hp : p ≠ 2) (ha : (p : ℤ) ∣ a) :
    ∃ roots : Fin 2 → L,
      (∀ i, roots i ^ 2 - algebraMap K L (a : K) * roots i +
        algebraMap K L (p : K) = 0) ∧ roots 0 ≠ roots 1 ∧ ∀ i, roots i ≠ 0 := by
  simp only [map_intCast, map_natCast]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((a : L) ^ 2 - 4 * (p : L))
    (by decide : 0 < (2 : ℕ))
  have hdisc : (a : L) ^ 2 ≠ 4 * (p : L) := by
    exact_mod_cast signed_discriminant hp ha
  let roots : Fin 2 → L := ![((a : L) + r) / 2, ((a : L) - r) / 2]
  have poly : ∀ i, roots i ^ 2 - (a : L) * roots i + (p : L) = 0 := by
    intro i
    fin_cases i <;> simp [roots] <;> linear_combination hr / 4
  refine ⟨roots, poly, ?_, ?_⟩
  · intro he
    change ((a : L) + r) / 2 = ((a : L) - r) / 2 at he
    have hz : r = 0 := by linear_combination he
    apply hdisc
    rw [hz] at hr
    linear_combination -hr
  · intro i hi
    have h := poly i
    rw [hi] at h
    have hn : (p : L) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact hn (by simpa using h)

#print axioms signed_roots

variable (K L : Type*) [Field K] [Field L] [CharZero L] [Algebra K L]
  [IsAlgClosed L] {p : ℕ} [Fact p.Prime] {a : ℤ} (hp : 2 < p) (ha : (p : ℤ) ∣ a)

noncomputable def signed_root_choice : Fin 2 → L :=
  (signed_roots K L (ne_of_gt hp) ha).choose

theorem signed_root_spec :
    (∀ i, signed_root_choice K L hp ha i ^ 2 - algebraMap K L (a : K) *
      signed_root_choice K L hp ha i + algebraMap K L (p : K) = 0) ∧
    signed_root_choice K L hp ha 0 ≠ signed_root_choice K L hp ha 1 ∧
    ∀ i, signed_root_choice K L hp ha i ≠ 0 :=
  (signed_roots K L (ne_of_gt hp) ha).choose_spec

#print axioms signed_root_spec

end Q484.Signed
