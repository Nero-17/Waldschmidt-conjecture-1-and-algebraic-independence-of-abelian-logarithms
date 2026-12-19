import Q484.HeightFull.ChosenJinSample

namespace Q484.HeightFull
open Finset
open scoped Classical

/-- At a fixed receiving place the same deletion works for all frequencies.
The auxiliary exceptional sets themselves need not coincide. -/
theorem chosenJinCommonDelete {Y U : Type} [Fintype Y]
    (ok keep : Y → Prop) (except : U → Finset Y) (weight : ℕ)
    (bound : ∀ u, (except u).card * weight ≤ Fintype.card Y)
    (good : ∀ u y, y ∉ except u → ok y ∧ keep y)
    (u₀ : U) :
    ∃ bad : Finset Y, (∀ y, y ∉ bad ↔ ok y ∧ keep y) ∧
      (∀ u, bad ⊆ except u) ∧ bad.card * weight ≤ Fintype.card Y ∧
      ∀ {Z : Type} [DecidableEq Z] (f : Y → Z),
        (bad.image f).card * weight ≤ Fintype.card Y ∧
        (∀ y, ¬ keep y → f y ∈ bad.image f) ∧
        (∀ y, f y ∉ bad.image f → ok y ∧ keep y) := by
  classical
  let bad := univ.filter fun y => ¬ (ok y ∧ keep y)
  have iffGood (y : Y) : y ∉ bad ↔ ok y ∧ keep y := by simp [bad]
  have sub (u : U) : bad ⊆ except u := by
    intro y hy
    by_contra h
    exact (iffGood y).mpr (good u y h) hy
  have count := (Nat.mul_le_mul_right weight (card_le_card (sub u₀))).trans (bound u₀)
  refine ⟨bad, iffGood, sub, count, ?_⟩
  intro Z inst f
  have out (y : Y) (h : f y ∉ bad.image f) : ok y ∧ keep y :=
    (iffGood y).mp fun hy => h (mem_image_of_mem f hy)
  refine ⟨(Nat.mul_le_mul_right weight card_image_le).trans count, ?_, out⟩
  intro y hy
  by_contra h
  exact hy (out y h).2

#print axioms chosenJinCommonDelete
end Q484.HeightFull
