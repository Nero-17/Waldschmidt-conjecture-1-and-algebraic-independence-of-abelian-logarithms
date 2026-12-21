import Mathlib

namespace Q484.Tensor

open scoped Classical

theorem jetSampleSize {ι : Type} [Fintype ι] {N m : ℕ} [NeZero N]
    (S : AddSubgroup (ι → ZMod N)) [Fintype S] (hm : S.index = m) :
    Fintype.card (Multiplicative S × Fin m) = N ^ Fintype.card ι ∧
    Nonempty (Multiplicative S × Fin m) ∧ 0 < m := by
  have count : Fintype.card (Multiplicative S × Fin m) = N ^ Fintype.card ι := by
    rw [Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_congr (Multiplicative.ofAdd : S ≃ Multiplicative S).symm]
    rw [mul_comm, ← hm]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using
      S.index_mul_card
  have pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have inhabited : Nonempty (Multiplicative S × Fin m) :=
    Fintype.card_pos_iff.mp (by rw [count]; exact pow_pos pos _)
  obtain ⟨x⟩ := inhabited
  exact ⟨count, ⟨x⟩, lt_of_le_of_lt (Nat.zero_le _) x.2.isLt⟩

end Q484.Tensor
