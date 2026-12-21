import Mathlib

namespace Q484.Tensor
open scoped BigOperators Classical

noncomputable def boxWord1712 {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] (box : Submodule K E)
    (coupling : Bool → Module.End K box)
    (localShift : Register → Shift → Module.End K box)
    (word : List (Bool ⊕ (Register × Shift))) : Module.End K box :=
  (word.map (Sum.elim coupling (fun u => localShift u.1 u.2))).prod

theorem boxWordStation1712 {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] (box : Submodule K E)
    (coupling : Bool → Module.End K box)
    (localShift : Register → Shift → Module.End K box)
    (R s : ℕ) (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K box) :
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i, (∑ j, term i j) = correction i +
        ∑ j, weight i j • boxWord1712 box coupling localShift (word i j)) ∧
      (∀ i j, term i (some j) = weight i j •
        boxWord1712 box coupling localShift (word i j)) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * R + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
  classical
  let term := fun (i : Fin s) (j : Option (Fin (count i))) =>
    j.elim (correction i) (fun a => weight i a • boxWord1712 box coupling localShift (word i a))
  have hcard (i : Fin s) : Fintype.card (Option (Fin (count i))) ≤ 3 * R + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact Nat.add_le_add_right (hc i) 1
  refine ⟨term,?_,fun _ _ => rfl,hcard,?_⟩
  · intro i
    exact Fintype.sum_option (term i)
  · rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _i : Fin s, (3 * R + 1) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hcard i)
      _ = _ := by simp

theorem boxWordLocalHead1712 {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] (box : Submodule K E)
    (coupling : Bool → Module.End K box) (localShift : Register → Shift → Module.End K box)
    (r : Register) (a : Shift) (word : List (Bool ⊕ (Register × Shift))) (x : box) :
    boxWord1712 box coupling localShift (.inr (r,a) :: word) x =
      localShift r a (boxWord1712 box coupling localShift word x) := by
  simp only [boxWord1712,List.map_cons,List.prod_cons,Sum.elim_inr,Module.End.mul_apply]
end Q484.Tensor

