import Q484.HeightFull.N6DeleteHallRows

namespace Q484.HeightFull
open Q484.Scales Finset
open scoped Classical

/-- The extra loss is measured relative to the original bad set.
Only the total loss is used to prove positivity of the denominator. -/
theorem n7ActualDeleteBudget
    {Y I V : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype I]
    (m N : ℕ) (exc removed : Finset Y)
    (extra : (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y)
    (total : exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y)
    (large : 1 < ⌊smoothR m⌋₊^40)
    (places : Finset V) (weight : V → ℝ) (cost : V → Y → ℝ)
    (bound : ℝ) (error : V → ℝ)
    (nonneg : ∀ v ∈ places, 0 ≤ weight v)
    (localBound : ∀ v ∈ places,
      ∑ y ∈ univ \ exc, cost v y ≤
        ((univ \ exc).card : ℝ) * (bound + error v)) :
    exc.card * N^2 ≤ removed.card * N^2 + (Fintype.card I + 2) * Fintype.card Y ∧
    0 < ((univ \ exc).card : ℝ) ∧
    (∑ y ∈ univ \ exc, ∑ v ∈ places, weight v * cost v y) /
        ((univ \ exc).card : ℝ) ≤
      (∑ v ∈ places, weight v) * bound + ∑ v ∈ places, weight v * error v := by
  have loss : exc.card ≤ removed.card + (exc \ removed).card := by
    have h := Finset.card_le_card (show exc ⊆ removed ∪ (exc \ removed) from by
      intro y hy
      by_cases h : y ∈ removed
      · exact mem_union.mpr (.inl h)
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hy,h⟩)))
    exact h.trans (Finset.card_union_le _ _)
  have small : exc.card < Fintype.card Y := by
    by_cases h : exc.card = 0
    · rw [h]
      exact Fintype.card_pos
    have lt := Nat.mul_lt_mul_of_pos_left large (Nat.pos_of_ne_zero h)
    rw [Nat.mul_one] at lt
    exact lt.trans_le total
  have positive : 0 < ((univ \ exc).card : ℝ) := by
    have h : 0 < (univ \ exc).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ exc), Finset.card_univ]
      exact Nat.sub_pos_of_lt small
    exact_mod_cast h
  refine ⟨?_, positive, ?_⟩
  · have h := Nat.mul_le_mul_right (N^2) loss
    rw [Nat.add_mul] at h
    exact h.trans (Nat.add_le_add_left extra _)
  · rw [Finset.sum_comm, Finset.sum_div]
    calc
      _ ≤ ∑ v ∈ places, weight v * (bound + error v) := by
        apply Finset.sum_le_sum
        intro v hv
        rw [← Finset.mul_sum, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (nonneg v hv)
        exact (div_le_iff₀ positive).mpr
          ((localBound v hv).trans_eq (mul_comm _ _))
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

#print axioms n7ActualDeleteBudget
end Q484.HeightFull
