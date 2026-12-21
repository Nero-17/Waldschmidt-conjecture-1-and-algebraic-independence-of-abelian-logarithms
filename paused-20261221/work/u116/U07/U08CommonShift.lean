import Q484.Main.JetCorrBudget

namespace Q484.Main
open Finset
/-- One sample avoids all tests. Its tuple costs give one bound for every
translate, with at most g exceptional indices in any given factor. -/
theorem common_shift_weighted_bound
    {Sample Test Place Row Index : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Test]
    [Fintype Place] [DecidableEq Index]
    (bad : Test → Finset Sample)
    (small : (∑ t, (bad t).card) < Fintype.card Sample)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget : ℝ)
    (cert : ∀ s, (∀ t, s ∉ bad t) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧
        (∑ v, weight v * cost s u v) ≤ budget ∧
        ∀ x v, ∃ i ∈ u, proximity s x v i ≤ cost s u v) :
    ∃ s, (∀ t, s ∉ bad t) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  classical
  have hlt : (univ.biUnion bad).card < (univ : Finset Sample).card := by
    rw [card_univ]
    exact lt_of_le_of_lt card_biUnion_le small
  obtain ⟨s, _, hs⟩ := exists_mem_notMem_of_card_lt_card hlt
  have good : ∀ t, s ∉ bad t := fun t ht => hs (mem_biUnion.mpr ⟨t, mem_univ _, ht⟩)
  refine ⟨s, good, fun v => ∑ u ∈ indices.powersetCard (g+1), cost s u v, ?_, ?_⟩
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun u hu => (cert s good u hu).2.1)).trans
      (by simp [Finset.sum_const, nsmul_eq_mul])
  · intro x v
    by_contra! h
    let exceptions := indices.filter (fun i =>
      (∑ a ∈ indices.powersetCard (g+1), cost s a v) < proximity s x v i)
    have hex : 0 < (exceptions.powersetCard (g+1)).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos (show g + 1 ≤ exceptions.card from h)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hex
    obtain ⟨hu, hc⟩ := mem_powersetCard.mp hu
    have hm : u ∈ indices.powersetCard (g+1) :=
      mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), hc⟩
    obtain ⟨i, hi, hp⟩ := (cert s good u hm).2.2 x v
    exact (not_lt_of_ge (hp.trans (Finset.single_le_sum
      (f := fun a => cost s a v) (fun a ha => (cert s good a ha).1 v) hm)))
      (mem_filter.mp (hu hi)).2

end Q484.Main
#print axioms Q484.Main.common_shift_weighted_bound
