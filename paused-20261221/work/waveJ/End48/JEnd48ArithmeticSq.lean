import Mathlib

namespace Q484.End48

theorem squarefree_3017 : Squarefree (3017 : ℕ) := by
  intro d hd
  have hle : d * d ≤ 3017 := Nat.le_of_dvd (by decide) hd
  have hlt : d < 55 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have check : ∀ i : Fin 55, i.val * i.val ∣ 3017 → i.val = 1 := by
    decide
  have hd1 : d = 1 := check ⟨d, hlt⟩ hd
  rw [hd1]
  exact isUnit_one

theorem quintic_discriminant_squarefree :
    Squarefree (5 ^ 5 - 2 ^ 2 * 3 ^ 3 : ℕ) := by
  exact squarefree_3017

theorem quintic_discriminant_no_prime_square {p : ℕ} (hp : p.Prime) :
    ¬ p ^ 2 ∣ (5 ^ 5 - 2 ^ 2 * 3 ^ 3 : ℕ) := by
  rw [pow_two]
  exact fun h => hp.ne_one (Nat.isUnit_iff.mp (quintic_discriminant_squarefree p h))

end Q484.End48
