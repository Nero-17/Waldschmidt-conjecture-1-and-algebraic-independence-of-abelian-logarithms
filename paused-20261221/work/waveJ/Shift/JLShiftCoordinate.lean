import JKLocal
import U08CommonShift

namespace Q484.Main
open Finset

theorem common_shift_of_unit_coordinates
    {Sample Test Place Row Index J : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Test]
    [Fintype Place] [DecidableEq Index]
    (K : Place → Type) [∀ v, NormedField (K v)]
    (bad : Test → Finset Sample)
    (small : (∑ t, (bad t).card) < Fintype.card Sample)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget : ℝ)
    (expenses : ∀ s, (∀ t, s ∉ bad t) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧ (∑ v, weight v * cost s u v) ≤ budget)
    (coordinates : ∀ s, (∀ t, s ∉ bad t) →
      ∀ u ∈ indices.powersetCard (g+1), ∀ x v,
        ∃ (terms : Finset J) (index : J → Index) (a b : J → K v),
          (∀ j ∈ terms, index j ∈ u) ∧
          (∑ j ∈ terms, a j * b j) = 1 ∧
          (∀ j ∈ terms, ‖b j‖ ≤ (2 : ℝ) ^ (-proximity s x v (index j))) ∧
          (∑ j ∈ terms, ‖a j‖) * (2 : ℝ) ^ (-cost s u v) ≤ 1) :
    ∃ s, (∀ t, s ∉ bad t) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  apply common_shift_weighted_bound bad small g indices weight hw cost proximity budget
  intro s good u hu
  obtain ⟨hn, hb⟩ := expenses s good u hu
  refine ⟨hn, hb, ?_⟩
  intro x v
  obtain ⟨terms, index, a, b, hi, hid, hval, hcost⟩ := coordinates s good u hu x v
  refine shift_proximity_of_coordinate u terms index hi (fun j => ‖a j‖)
    (fun j => ‖a j * b j‖) (proximity s x v) (cost s u v)
    (fun j _ => norm_nonneg _) ?_ ?_ hcost
  · intro j hj
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hval j hj) (norm_nonneg _)
  · have h := norm_sum_le terms (fun j => a j * b j)
    rw [hid, norm_one] at h
    exact h

end Q484.Main

#print axioms Q484.Main.common_shift_of_unit_coordinates
