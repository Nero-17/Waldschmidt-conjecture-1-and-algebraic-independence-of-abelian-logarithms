import JLShiftCoordinate
import JKCombined
import U08CommonShift

namespace Q484.Main
open Finset

theorem common_shift_three_coordinates
    {Sample Inc Collision RowTest Place Row Index J : Type}
    [Fintype Sample] [DecidableEq Sample] [Nonempty Sample] [Fintype Inc] [Fintype Collision] [Fintype RowTest]
    [Fintype Place] [DecidableEq Index]
    (K : Place → Type) [∀ v, NormedField (K v)]
    (bad : Inc → Finset Sample) (repeatBad : Collision → Finset Sample) (rowBad : RowTest → Finset Sample)
    (N C D R : ℕ)
    (incidence : (∑ i, (bad i).card) * N^2 ≤ Fintype.card Inc * C * Fintype.card Sample)
    (collision : (∑ i, (repeatBad i).card) * N^2 ≤ Fintype.card Collision * Fintype.card Sample)
    (rows : (∑ i, (rowBad i).card) * D ≤ R * Fintype.card Sample)
    (room : (Fintype.card Inc * C + Fintype.card Collision) * D + R * N^2 < N^2 * D)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget : ℝ)
    (expenses : ∀ s, (∀ t, s ∉ bad t) → (∀ t, s ∉ repeatBad t) → (∀ t, s ∉ rowBad t) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧ (∑ v, weight v * cost s u v) ≤ budget)
    (coordinates : ∀ s, (∀ t, s ∉ bad t) → (∀ t, s ∉ repeatBad t) → (∀ t, s ∉ rowBad t) →
      ∀ u ∈ indices.powersetCard (g+1), ∀ x v,
        ∃ (terms : Finset J) (index : J → Index) (a b : J → K v),
          (∀ j ∈ terms, index j ∈ u) ∧
          (∑ j ∈ terms, a j * b j) = 1 ∧
          (∀ j ∈ terms, ‖b j‖ ≤ (2 : ℝ) ^ (-proximity s x v (index j))) ∧
          (∑ j ∈ terms, ‖a j‖) * (2 : ℝ) ^ (-cost s u v) ≤ 1) :
    ∃ s, (∀ t, s ∉ bad t) ∧ (∀ t, s ∉ repeatBad t) ∧ (∀ t, s ∉ rowBad t) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  have small := shift_three_bad_families bad repeatBad rowBad N C D R incidence collision rows room
  obtain ⟨s, good, hB⟩ := common_shift_of_unit_coordinates (J := J) K
    (Sum.elim bad (Sum.elim repeatBad rowBad)) small g indices weight hw cost proximity budget
    (fun s h => expenses s (fun i => h (.inl i)) (fun i => h (.inr (.inl i))) (fun i => h (.inr (.inr i))))
    (fun s h => coordinates s (fun i => h (.inl i)) (fun i => h (.inr (.inl i))) (fun i => h (.inr (.inr i))))
  exact ⟨s, fun i => good (.inl i), fun i => good (.inr (.inl i)), fun i => good (.inr (.inr i)), hB⟩
end Q484.Main
#print axioms Q484.Main.common_shift_three_coordinates
