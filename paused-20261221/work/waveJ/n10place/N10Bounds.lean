import Mathlib

namespace Q484.TraceFull

theorem n10UniformPositiveBound {Place Sample : Type*} [Finite Place]
    (value : Place → Sample → ℝ)
    (localBound : ∀ v, ∃ B : ℝ, ∀ x, value v x ≤ B) :
    ∃ B : ℝ, 0 < B ∧ ∀ v x, value v x ≤ B := by
  classical
  choose bound hbound using localBound
  obtain ⟨B, hB⟩ := (Set.finite_range bound).bddAbove
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun v x => (hbound v x).trans
      ((hB (Set.mem_range_self v)).trans (le_max_right _ _))⟩

theorem n10FiniteSampleBound {Place Sample : Type*} [Finite Place] [Finite Sample]
    (value : Place → Sample → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v x, value v x ≤ B := by
  apply n10UniformPositiveBound
  intro v
  obtain ⟨B, hB⟩ := (Set.finite_range (value v)).bddAbove
  exact ⟨B, fun x => hB (Set.mem_range_self x)⟩

end Q484.TraceFull
