import Mathlib

namespace Q484.JNRankTrace

open Finset

/-- A conjugation-stable family in a totally imaginary field can be
sampled once per place without changing the total local degree.
The predicate is required at each retained embedding only. -/
theorem selectComplexPlaces {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : ι → ι) (inv : Function.Involutive conj)
    (places : Finset ι) (closed : ∀ x ∈ places, conj x ∈ places)
    (nonreal : ∀ x ∈ places, conj x ≠ x)
    (good : ι → Prop) (available : ∀ x ∈ places, good x)
    (avoid : Finset ι) (away : Disjoint places avoid) :
    ∃ reps : Finset ι, (∀ x ∈ reps, conj x ∉ reps) ∧
      (∀ x ∈ reps, x ∉ avoid ∧ conj x ∉ avoid ∧ good x) ∧
      2 * reps.card = places.card ∧ reps ∪ reps.image conj = places := by
  classical
  let index := Fintype.equivFin ι
  let reps := places.filter (fun x => index x < index (conj x))
  have sub : reps ⊆ places := filter_subset _ _
  have sep : ∀ x ∈ reps, conj x ∉ reps := by
    intro x hx h
    have hlt := (mem_filter.mp h).2
    rw [inv x] at hlt
    exact (lt_asymm (mem_filter.mp hx).2 hlt)
  have cover : reps ∪ reps.image conj = places := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h
      · exact sub h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact closed y (sub hy)
    · intro hx
      rcases lt_or_gt_of_ne (index.injective.ne (nonreal x hx)) with h | h
      · apply mem_union_right
        exact mem_image.mpr ⟨conj x, mem_filter.mpr
          ⟨closed x hx, by rw [inv x]; exact h⟩, inv x⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
  have dis : Disjoint reps (reps.image conj) := by
    apply Finset.disjoint_left.mpr
    intro x hx him
    obtain ⟨y, hy, rfl⟩ := mem_image.mp him
    exact sep y hy hx
  refine ⟨reps, sep, ?_, ?_, cover⟩
  · intro x hx
    exact ⟨Finset.disjoint_left.mp away (sub hx),
      Finset.disjoint_left.mp away (closed x (sub hx)), available x (sub hx)⟩
  · have count := congrArg Finset.card cover
    rw [card_union_of_disjoint dis, card_image_of_injective _ inv.injective] at count
    simpa only [two_mul] using count

end Q484.JNRankTrace
