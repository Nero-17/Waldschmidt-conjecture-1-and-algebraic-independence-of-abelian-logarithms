import JKCombined

namespace Q484.Main
open Finset

/- Manuscript line 922. The incidence/collision count and the two heavy-row
   counts are inputs. The pointwise certificate is supplied for good samples. -/
theorem shift_four_same_sample
    {Sample Inc Collision Row₁ Row₂ Point : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Inc] [Fintype Collision]
    [Fintype Row₁] [Fintype Row₂]
    (bad : Inc → Finset Sample) (repeatBad : Collision → Finset Sample)
    (left : Row₁ → Finset Sample) (right : Row₂ → Finset Sample)
    (N A : ℕ)
    (pairs : ((∑ i, (bad i).card) + (∑ i, (repeatBad i).card)) * N^2 ≤
      A * Fintype.card Sample)
    (room : A * 3 < N^2)
    (hl : (∑ i, (left i).card) * 3 < Fintype.card Sample)
    (hr : (∑ i, (right i).card) * 3 < Fintype.card Sample)
    (cert : Sample → Point → Prop)
    (valid : ∀ s, (∀ i, s ∉ bad i) → (∀ i, s ∉ repeatBad i) →
      (∀ i, s ∉ left i) → (∀ i, s ∉ right i) → ∀ x, cert s x) :
    ∃ s, (∀ i, s ∉ bad i) ∧ (∀ i, s ∉ repeatBad i) ∧
      (∀ i, s ∉ left i) ∧ (∀ i, s ∉ right i) ∧ ∀ x, cert s x := by
  classical
  have hs : 0 < Fintype.card Sample := lt_of_le_of_lt (Nat.zero_le _) hl
  have hp : ((∑ i, (bad i).card) + (∑ i, (repeatBad i).card)) * 3 <
      Fintype.card Sample := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N^2))
    rw [mul_right_comm _ 3, mul_comm (Fintype.card Sample)]
    exact (Nat.mul_le_mul_right 3 pairs).trans_lt
      (by rw [mul_right_comm A]; exact Nat.mul_lt_mul_of_pos_right room hs)
  let allBad := Sum.elim bad (Sum.elim repeatBad (Sum.elim left right))
  have small : (∑ i, (allBad i).card) < Fintype.card Sample := by
    simp only [allBad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    omega
  have hlt : (univ.biUnion allBad).card < (univ : Finset Sample).card := by
    rw [card_univ]
    exact lt_of_le_of_lt card_biUnion_le small
  obtain ⟨s, _, hs'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have good : ∀ i, s ∉ allBad i :=
    fun i h => hs' (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
  have a : ∀ i, s ∉ bad i := fun i => good (.inl i)
  have b : ∀ i, s ∉ repeatBad i := fun i => good (.inr (.inl i))
  have l : ∀ i, s ∉ left i := fun i => good (.inr (.inr (.inl i)))
  have r : ∀ i, s ∉ right i := fun i => good (.inr (.inr (.inr i)))
  exact ⟨s, a, b, l, r, valid s a b l r⟩

end Q484.Main
