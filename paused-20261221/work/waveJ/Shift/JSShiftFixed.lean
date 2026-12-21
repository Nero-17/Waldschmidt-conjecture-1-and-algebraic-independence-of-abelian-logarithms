import U08CommonShift
namespace Q484.Main
open Finset
theorem shift_fixed_cost {Place X Index : Type} [Fintype Place] [DecidableEq Index]
    (g : ℕ) (indices : Finset Index) (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (adj det aux : Finset Index → Place → ℝ) (proximity : X → Place → Index → ℝ)
    (A D U : ℝ)
    (cert : ∀ t ∈ indices.powersetCard (g+1),
      (∀ v, 0 ≤ adj t v ∧ 0 ≤ det t v ∧ 0 ≤ aux t v) ∧
      (∑ v, weight v * adj t v) ≤ A ∧ (∑ v, weight v * det t v) ≤ D ∧
      (∑ v, weight v * aux t v) ≤ U ∧
      ∀ x v, ∃ i ∈ t, proximity x v i ≤ adj t v + det t v + aux t v) :
    ∃ B : Place → ℝ, (∑ v, weight v * B v) ≤
      ((indices.powersetCard (g+1)).card : ℝ) * (A+D+U) ∧
      ∀ x v, (indices.filter (fun i => B v < proximity x v i)).card ≤ g := by
  classical
  obtain ⟨_, _, hB⟩ := common_shift_weighted_bound
    (Sample := Unit) (Test := Empty) (fun _ => ∅) (by simp) g indices weight hw
    (fun _ t v => adj t v + det t v + aux t v) (fun _ => proximity) (A+D+U)
    (by
      intro _ _ t ht
      obtain ⟨hn, ha, hd, hu, h⟩ := cert t ht
      refine ⟨fun v => add_nonneg (add_nonneg (hn v).1 (hn v).2.1) (hn v).2.2, ?_, h⟩
      simp only [mul_add, sum_add_distrib]
      exact add_le_add (add_le_add ha hd) hu)
  exact hB
end Q484.Main
#print axioms Q484.Main.shift_fixed_cost
