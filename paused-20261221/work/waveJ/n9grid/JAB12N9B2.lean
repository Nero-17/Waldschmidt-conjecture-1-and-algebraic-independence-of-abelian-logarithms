import JV10Column1802
open Finset Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main
theorem columnJointRows_budgetAB
    {n N q D missed : ℕ} [NeZero N]
    (bad : Finset (Fin n → ZMod N)) (hb : bad.card ≤ D)
    (hfree : ∀ j : Option (Fin n), Fintype.card (Option (Fin n) → Fin n → ZMod N) =
      N ^ n * Fintype.card ({i : Option (Fin n) // i ≠ j} → Fin n → ZMod N))
    (hrows : missed * q ≤ Fintype.card (Option (Fin n) → Fin n → ZMod N) +
      (∑ j : Option (Fin n), bad.card *
        Fintype.card ({i : Option (Fin n) // i ≠ j} → Fin n → ZMod N)) * q) :
    missed * q * N ^ n ≤ Fintype.card (Option (Fin n) → Fin n → ZMod N) *
      (N ^ n + (n + 1) * D * q) := by
  have hsum : N ^ n * (∑ j : Option (Fin n), bad.card *
        Fintype.card ({i : Option (Fin n) // i ≠ j} → Fin n → ZMod N)) =
      (n + 1) * bad.card * Fintype.card (Option (Fin n) → Fin n → ZMod N) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _j : Option (Fin n), bad.card *
          Fintype.card (Option (Fin n) → Fin n → ZMod N) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm, ← hfree j]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_option, Fintype.card_fin, smul_eq_mul]
        ring
  refine (Nat.mul_le_mul_right (N^n) hrows).trans ?_
  calc
    _ = Fintype.card (Option (Fin n) → Fin n → ZMod N) * N ^ n +
        (N ^ n * (∑ j : Option (Fin n), bad.card *
          Fintype.card ({i : Option (Fin n) // i ≠ j} → Fin n → ZMod N))) * q := by ring
    _ = Fintype.card (Option (Fin n) → Fin n → ZMod N) *
        (N ^ n + (n + 1) * bad.card * q) := by rw [hsum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)) _)

theorem columnJointRows_strictAB
    {n N q D missed : ℕ} [NeZero N]
    (hbudget : missed * q * N ^ n ≤ Fintype.card (Option (Fin n) → Fin n → ZMod N) *
        (N ^ n + (n + 1) * D * q))
    (hgap : N ^ n + (n + 1) * D * q < q * N ^ n) :
    missed < Fintype.card (Option (Fin n) → Fin n → ZMod N) := by
  have hpos : 0 < Fintype.card (Option (Fin n) → Fin n → ZMod N) := Fintype.card_pos
  have hlt : missed * (q * N ^ n) <
        Fintype.card (Option (Fin n) → Fin n → ZMod N) * (q * N ^ n) := by
    rw [← mul_assoc missed]
    exact lt_of_le_of_lt hbudget (Nat.mul_lt_mul_of_pos_left hgap hpos)
  exact lt_of_not_ge fun hge => (not_lt_of_ge (Nat.mul_le_mul_right _ hge)) hlt
end Q484.Main
