import JShiftBad
import JShiftDen

namespace Q484.Main
open Finset

/-- The first one plus the sum of the degrees many integer shifts suffice.
The product clearing all fractions is taken at the very same good shift. -/
theorem integral_shift_clear_fractions
    {Test Place Row Index K : Type}
    [Fintype Test] [DecidableEq Test] [Fintype Place] [DecidableEq Index]
    [Field K] [CharZero K] [DecidableEq K]
    (num : ℕ → Test → K) (p : Test → Polynomial K) (hne : ∀ t, p t ≠ 0)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : ℕ → Finset Index → Place → ℝ)
    (proximity : ℕ → Row → Place → Index → ℝ)
    (budget : ℝ)
    (cert : ∀ s : ℕ, s ≤ ∑ t, (p t).natDegree → (∀ t, (p t).eval (s : K) ≠ 0) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧
        (∑ v, weight v * cost s u v) ≤ budget ∧
        ∀ x v, ∃ i ∈ u, proximity s x v i ≤ cost s u v) :
    ∃ s : ℕ, s ≤ ∑ t, (p t).natDegree ∧
      (∀ t, (p t).eval (s : K) ≠ 0) ∧ (∏ t, (p t).eval (s : K)) ≠ 0 ∧
      (∀ t, (∏ j, (p j).eval (s : K)) * (num s t / (p t).eval (s : K)) =
        (∏ j ∈ univ.erase t, (p j).eval (s : K)) * num s t) ∧
      ∃ B : Place → ℝ, (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
        ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  classical
  let N := ∑ t, (p t).natDegree
  let point : Fin (N+1) → K := fun s => (s.val : K)
  have hinj : Function.Injective point := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (R := K) h)
  let den := fun (s : Fin (N+1)) (t : Test) => (p t).eval (point s)
  have small : (∑ t, (univ.filter (fun s => den s t = 0)).card) <
      Fintype.card (Fin (N+1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (shift_bad_sum_le_natDegree point hinj p hne
      (fun t => univ.filter (fun s => den s t = 0))
      (fun _ _ hs => (mem_filter.mp hs).2)) (Nat.lt_succ_self N)
  obtain ⟨s, h⟩ := common_shift_clear_fractions (fun s : Fin (N+1) => num s.val) den small
    g indices weight hw (fun s => cost s.val) (fun s => proximity s.val) budget
    (fun s => cert s.val (Nat.le_of_lt_succ s.isLt))
  exact ⟨s.val, Nat.le_of_lt_succ s.isLt, h⟩

end Q484.Main
#print axioms Q484.Main.integral_shift_clear_fractions
