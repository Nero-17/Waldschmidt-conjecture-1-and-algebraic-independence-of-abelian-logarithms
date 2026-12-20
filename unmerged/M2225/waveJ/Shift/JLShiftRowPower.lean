import Mathlib

namespace Q484.Main

open Finset

theorem shift_row_power_count {Sample Grid Rest : Type*}
    [Fintype Sample] [Fintype Grid] [Fintype Rest] [DecidableEq Grid]
    {c : ℕ} (split : Sample ≃ ((Fin c → Grid) × Rest)) (B : Finset Grid) :
    (univ.filter (fun s : Sample => ∀ i, (split s).1 i ∈ B)).card =
      B.card ^ c * Fintype.card Rest := by
  classical
  let e : {s : Sample // ∀ i, (split s).1 i ∈ B} ≃ ((Fin c → ↥B) × Rest) :=
    { toFun := fun s => (fun i => ⟨(split s.val).1 i, s.property i⟩, (split s.val).2)
      invFun := fun p => ⟨split.symm (fun i => (p.1 i).val, p.2), by
        intro i
        simp only [Equiv.apply_symm_apply]
        exact (p.1 i).property⟩
      left_inv := by
        intro s
        apply Subtype.ext
        exact split.symm_apply_apply s.val
      right_inv := by
        intro p
        apply Prod.ext
        · funext i
          apply Subtype.ext
          simp
        · simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [Fintype.card_fun]

theorem shift_row_power_bound {Sample Grid Rest : Type*}
    [Fintype Sample] [Fintype Grid] [Fintype Rest] [DecidableEq Grid]
    {c : ℕ} (split : Sample ≃ ((Fin c → Grid) × Rest)) (B : Finset Grid) :
    (univ.filter (fun s : Sample => ∀ i, (split s).1 i ∈ B)).card *
      Fintype.card Grid ^ c ≤ B.card ^ c * Fintype.card Sample := by
  rw [shift_row_power_count split B, Fintype.card_congr split]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  exact le_of_eq (by ac_rfl)

end Q484.Main

#print axioms Q484.Main.shift_row_power_bound
