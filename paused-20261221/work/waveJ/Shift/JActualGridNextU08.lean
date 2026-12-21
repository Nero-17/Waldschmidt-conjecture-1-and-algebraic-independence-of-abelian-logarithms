import U08CommonShift
namespace Q484.Main
open Finset
theorem actual_frequency_shift_bound
    {Sample Frequency Jet Place Row Index : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Frequency] [Fintype Jet]
    [Fintype Place] [DecidableEq Index]
    (bad : Frequency × Jet → Finset Sample)
    (allowance : Frequency → ℕ)
    (hbudget : ∀ i, (univ.biUnion fun j => bad (i,j)).card ≤ allowance i)
    (htotal : (∑ i, allowance i) < Fintype.card Sample)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget : ℝ)
    (cert : ∀ s, (∀ i j, s ∉ bad (i,j)) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧
        (∑ v, weight v * cost s u v) ≤ budget ∧
        ∀ x v, ∃ i ∈ u, proximity s x v i ≤ cost s u v) :
    ∃ s, (∀ i j, s ∉ bad (i,j)) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  classical
  let failures : Frequency → Finset Sample := fun i => univ.biUnion fun j => bad (i,j)
  have small : (∑ i, (failures i).card) < Fintype.card Sample :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hbudget i) htotal
  have good (s : Sample) (hs : ∀ i, s ∉ failures i) : ∀ i j, s ∉ bad (i,j) := by
    intro i j hj
    exact hs i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  obtain ⟨s, hs, B, hb⟩ := common_shift_weighted_bound failures small g indices
    weight hw cost proximity budget (fun s hs => cert s (good s hs))
  exact ⟨s, good s hs, B, hb⟩
end Q484.Main
