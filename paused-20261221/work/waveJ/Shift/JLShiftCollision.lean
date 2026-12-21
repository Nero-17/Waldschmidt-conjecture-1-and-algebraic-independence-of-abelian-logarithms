import Q484.Main.JetCorrBudget

namespace Q484.Main
open Finset

variable {Sample Grid Rest : Type} [Fintype Sample] [Fintype Grid]
  [Fintype Rest] [DecidableEq Grid]

/-- A repeated pair is determined by the first shift and the other draws. -/
theorem shift_pair_collision_card (split : Sample ≃ ((Fin 2 → Grid) × Rest)) :
    (univ.filter (fun s => (split s).1 0 = (split s).1 1)).card *
      Fintype.card Grid ≤ Fintype.card Sample := by
  classical
  let bad := univ.filter (fun s => (split s).1 0 = (split s).1 1)
  let keep : ↥bad → Grid × Rest := fun s => ((split s.val).1 0, (split s.val).2)
  have inj : Function.Injective keep := by
    intro s t h
    have h0 : (split s.val).1 0 = (split t.val).1 0 := congrArg Prod.fst h
    have hs : (split s.val).1 0 = (split s.val).1 1 := (mem_filter.mp s.property).2
    have ht : (split t.val).1 0 = (split t.val).1 1 := (mem_filter.mp t.property).2
    apply Subtype.ext
    apply split.injective
    refine Prod.ext ?_ (congrArg (fun p : Grid × Rest => p.2) h)
    funext i
    fin_cases i
    · exact h0
    · exact hs.symm.trans (h0.trans ht)
  have bound : bad.card ≤ Fintype.card Grid * Fintype.card Rest := by
    simpa only [Fintype.card_coe, Fintype.card_prod] using
      Fintype.card_le_of_injective keep inj
  calc
    _ ≤ (Fintype.card Grid * Fintype.card Rest) * Fintype.card Grid :=
      Nat.mul_le_mul_right _ bound
    _ = Fintype.card Sample := by
      rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, pow_two]
      ac_rfl

theorem shift_pair_collision_square (split : Sample ≃ ((Fin 2 → Grid) × Rest))
    (N g : ℕ) (hg : 0 < g) (size : Fintype.card Grid = N ^ (2 * g)) :
    (univ.filter (fun s => (split s).1 0 = (split s).1 1)).card * N ^ 2 ≤
      Fintype.card Sample := by
  apply le_trans _ (shift_pair_collision_card split)
  apply Nat.mul_le_mul_left
  rw [size]
  by_cases hn : N = 0
  · simp [hn]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Q484.Main
#print axioms Q484.Main.shift_pair_collision_card
#print axioms Q484.Main.shift_pair_collision_square
