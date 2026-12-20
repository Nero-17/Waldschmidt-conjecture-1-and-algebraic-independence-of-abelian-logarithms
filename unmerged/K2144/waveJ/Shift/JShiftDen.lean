import U08CommonShift

namespace Q484.Main
open Finset

/-- At the same shift as the weighted proximity estimate, clear every
fraction by one nonzero product. The cleared numerators use no division. -/
theorem common_shift_clear_fractions
    {Sample Test Place Row Index K : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Test] [DecidableEq Test]
    [Fintype Place] [DecidableEq Index] [Field K] [DecidableEq K]
    (num den : Sample → Test → K)
    (small : (∑ t, (univ.filter (fun s => den s t = 0)).card) < Fintype.card Sample)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget : ℝ)
    (cert : ∀ s, (∀ t, den s t ≠ 0) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧
        (∑ v, weight v * cost s u v) ≤ budget ∧
        ∀ x v, ∃ i ∈ u, proximity s x v i ≤ cost s u v) :
    ∃ s, (∀ t, den s t ≠ 0) ∧ (∏ t, den s t) ≠ 0 ∧
      (∀ t, (∏ j, den s j) * (num s t / den s t) =
        (∏ j ∈ univ.erase t, den s j) * num s t) ∧
      ∃ B : Place → ℝ, (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
        ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  classical
  obtain ⟨s, hs, hB⟩ := common_shift_weighted_bound
    (fun t => univ.filter (fun s => den s t = 0)) small g indices weight hw
    cost proximity budget (fun s h => cert s (fun t ht =>
      h t (mem_filter.mpr ⟨mem_univ _, ht⟩)))
  have hn : ∀ t, den s t ≠ 0 := fun t ht =>
    hs t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  refine ⟨s, hn, prod_ne_zero_iff.mpr (fun t _ => hn t), ?_, hB⟩
  intro t
  rw [← prod_erase_mul _ (den s) (mem_univ t), mul_assoc,
    mul_comm (den s t), div_mul_cancel₀ _ (hn t)]

end Q484.Main
#print axioms Q484.Main.common_shift_clear_fractions
