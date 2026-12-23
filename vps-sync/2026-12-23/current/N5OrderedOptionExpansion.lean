import JV10RowsB1712

namespace Q484.Tensor
open scoped BigOperators Classical

/-- Distribution in a possibly noncommutative semiring. The first station
stays on the left of every product obtained from the remaining stations. -/
theorem n5OrderedOptionProd {A : Type*} [Semiring A] {s : ℕ}
    (count : Fin s → ℕ) (term : ∀ i, Option (Fin (count i)) → A) :
    (List.ofFn (fun i => ∑ j, term i j)).prod =
      ∑ p : (∀ i, Option (Fin (count i))), (List.ofFn (fun i => term i (p i))).prod := by
  induction s with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ s ih =>
    let α := fun i : Fin (s+1) => Option (Fin (count i))
    rw [← (Fin.consEquiv α).sum_comp, Fintype.sum_prod_type]
    rw [List.ofFn_succ, List.prod_cons,
      ih (fun i => count i.succ) (fun i => term i.succ), Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ]

theorem n5OrderedOptionExpansion {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] (box : Submodule K E)
    (coupling : Bool → Module.End K box)
    (localShift : Register → Shift → Module.End K box)
    (R s : ℕ) (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K box) :
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i, term i none = correction i) ∧
      (∀ i j, term i (some j) = weight i j •
        boxWord1712 box coupling localShift (word i j)) ∧
      (∀ i, (∑ j, term i j) = correction i +
        ∑ j, weight i j • boxWord1712 box coupling localShift (word i j)) ∧
      (List.ofFn (fun i => ∑ j, term i j)).prod =
        (∑ p : (∀ i, Option (Fin (count i))), (List.ofFn (fun i => term i (p i))).prod) ∧
      (List.ofFn (fun i => correction i +
        ∑ j, weight i j • boxWord1712 box coupling localShift (word i j))).prod =
        (∑ p : (∀ i, Option (Fin (count i))), (List.ofFn (fun i => term i (p i))).prod) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * R + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s ∧
      (∑ p : (∀ i, Option (Fin (count i))), ∑ i, (p i).elim 0 (fun j => (word i j).length)) ≤
        (3 * R + 1)^s * ∑ i, Finset.univ.sup (fun j => (word i j).length) := by
  obtain ⟨term,station,someTerm,perStation,paths⟩ :=
    boxWordStation1712 box coupling localShift R s count hc word weight correction
  have expansion := n5OrderedOptionProd count term
  refine ⟨term,?_,someTerm,station,expansion,?_,perStation,paths,?_⟩
  · intro i
    have eq := station i
    rw [Fintype.sum_option] at eq
    simp only [someTerm] at eq
    exact add_right_cancel eq
  · simp_rw [station] at expansion
    exact expansion
  · let L := ∑ i, Finset.univ.sup (fun j => (word i j).length)
    have single (p : ∀ i, Option (Fin (count i))) :
        (∑ i, (p i).elim 0 (fun j => (word i j).length)) ≤ L := by
      apply Finset.sum_le_sum
      intro i _
      cases p i with
      | none => exact Nat.zero_le _
      | some j => exact Finset.le_sup (f := fun k => (word i k).length) (Finset.mem_univ j)
    calc
      _ ≤ ∑ _p : (∀ i, Option (Fin (count i))), L :=
        Finset.sum_le_sum (fun p _ => single p)
      _ = Fintype.card ((i : Fin s) → Option (Fin (count i))) * L := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right L paths

#print axioms n5OrderedOptionProd
#print axioms n5OrderedOptionExpansion
end Q484.Tensor
