import JV10ShiftWord1720

namespace Q484.Tensor
open scoped Classical
noncomputable section
variable {K I Register Shift Label : Type} [Field K] [Fintype I]

def registerBox106 (cell : Register → I → Label) (chosen : Register → Label) :
    Submodule K (I → K) where
  carrier := {x | ∀ r i, cell r i ≠ chosen r → x i = 0}
  zero_mem' := by intro r i hi; rfl
  add_mem' := by
    intro x y hx hy r i hi
    exact show x i + y i = 0 by rw [hx r i hi, hy r i hi, add_zero]
  smul_mem' := by
    intro a x hx r i hi
    exact show a * x i = 0 by rw [hx r i hi, mul_zero]

theorem registerStation106 (cell : Register → I → Label) (chosen : Register → Label)
    (coupling : Bool → Module.End K (I → K))
    (shift : Register → Shift → Module.End K (I → K))
    (M : Register → Shift → Matrix I I K)
    (hM : ∀ r a x i, shift r a x i = ∑ j, M r a i j * x j)
    (localZero : ∀ r a i j, cell r i ≠ cell r j → M r a i j = 0)
    (otherZero : ∀ r a k, k ≠ r → ∀ i j, cell k i ≠ cell k j → M r a i j = 0)
    (hc : ∀ b, ∀ x ∈ registerBox106 (K := K) cell chosen,
      coupling b x ∈ registerBox106 cell chosen)
    (R s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K (I → K)) :
    let box := registerBox106 (K := K) cell chosen
    (∀ r a, ∀ x ∈ box, shift r a x ∈ box) ∧
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i (x : box), correction i (box.subtype x) + box.subtype ((∑ j, term i j) x) =
        correction i (box.subtype x) + ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x)) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
  intro box
  have hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box := by
    intro r a x hx k i hi
    rw [hM]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : cell k j = chosen k
    · have hne : cell k i ≠ cell k j := fun h => hi (h.trans hj)
      have hz : M r a i j = 0 := by
        by_cases hk : k = r
        · subst k
          exact localZero r a i j hne
        · exact otherZero r a k hk i j hne
      rw [hz, zero_mul]
    · have hzero : x j = 0 := hx k j hj
      rw [hzero, mul_zero]
  obtain ⟨term,ht,hcount⟩ := embedStation1720 box coupling shift hc hs R s count hn
    word weight (fun _ => 0)
  refine ⟨hs,term,?_,hcount⟩
  intro i x
  exact congrArg (fun y => correction i (box.subtype x) + y)
    (by simpa only [LinearMap.zero_apply, map_zero, zero_add] using ht i x)
end
end Q484.Tensor
