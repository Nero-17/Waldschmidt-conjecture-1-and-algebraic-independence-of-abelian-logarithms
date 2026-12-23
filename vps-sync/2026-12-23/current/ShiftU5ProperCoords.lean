import Mathlib
namespace Q484.Sampling
open Finset
open scoped Classical

theorem shiftU5ProperCoords (k d L₁ : ℕ) (hk : 2 ≤ k) :
    (univ.filter (fun f : Fin k → Option (Fin L₁ × Fin d) => ∃ i, f i = none)).card =
      (1 + d * L₁)^k - (d * L₁)^k ∧
    (univ.filter (fun f : Fin k → Option (Fin L₁ × Fin d) => ∀ i, f i = none)).card = 1 ∧
    (fun _ : Fin k => (none : Option (Fin L₁ × Fin d))) ∈
      univ.filter (fun f : Fin k → Option (Fin L₁ × Fin d) => ∃ i, f i = none) := by
  let fill := fun (x : Fin k → Fin L₁ × Fin d) (i : Fin k) => some (x i)
  have hinj : Function.Injective fill := by
    intro x y h
    exact funext fun i => Option.some.inj (congrFun h i)
  have hproper : univ.filter (fun f : Fin k → Option (Fin L₁ × Fin d) => ∃ i, f i = none) =
      univ \ univ.image fill := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image]
    constructor
    · rintro ⟨i, hi⟩ ⟨x, rfl⟩
      cases hi
    · intro h
      by_contra! hall
      have hx : ∀ i, ∃ x, some x = f i := by
        intro i
        cases he : f i with
        | none => exact (hall i he).elim
        | some x => exact ⟨x, rfl⟩
      choose x hx using hx
      exact h ⟨x, funext hx⟩
  have hempty : univ.filter (fun f : Fin k → Option (Fin L₁ × Fin d) => ∀ i, f i = none) =
      {fun _ => none} := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff]
  refine ⟨?_, by rw [hempty, card_singleton], mem_filter.mpr ⟨mem_univ _, ⟨⟨0, by omega⟩, rfl⟩⟩⟩
  rw [hproper, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj]
  simp only [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Nat.mul_comm L₁ d, Nat.add_comm (d * L₁) 1]

end Q484.Sampling
