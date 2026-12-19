import Q484.Readout.GridComplete

namespace Q484.Mixed
open Q484.Readout Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {I : Type} [DecidableEq I] {N : ℕ} [NeZero N]

private def swapMixedRow (j : I) : Equiv.Perm (FullGrid I N) :=
  let f : FullGrid I N → FullGrid I N :=
    fun x => (x.1, x.2.2 j, Function.update x.2.2 j x.2.1)
  have hf : Function.Involutive f := by
    intro x
    simp [f]
  ⟨f, f, hf, hf⟩

variable [Fintype I]

private theorem centerBad (B : Fin N → Finset (I → ZMod N)) {C : ℕ}
    (hb : ∀ a, (B a).card * N^2 ≤ C * Nat.card (I → ZMod N)) :
    (univ.filter (fun x : FullGrid I N => x.2.1 ∈ B x.1)).card * N^2 ≤
      C * Nat.card (FullGrid I N) := by
  have count : (univ.filter (fun x : FullGrid I N => x.2.1 ∈ B x.1)).card =
      (∑ a, (B a).card) * Fintype.card (I → I → ZMod N) := by
    rw [card_filter, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro a _
    have he : (univ.filter fun y => y ∈ B a) = B a := by ext; simp
    rw [Fintype.sum_prod_type, ← he, card_filter, sum_mul]
    apply sum_congr rfl
    intro y _
    by_cases hy : y ∈ B a <;> simp [hy]
  rw [count, mul_right_comm, sum_mul]
  refine (Nat.mul_le_mul_right _ (sum_le_sum (fun a _ => hb a))).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, FullGrid,
    GridBlock, Nat.card_eq_fintype_card, Fintype.card_prod]
  exact le_of_eq (by ring)

theorem fullGrid_bad_rows (B : Fin N → Finset (I → ZMod N)) {C : ℕ}
    (hb : ∀ a, (B a).card * N^2 ≤ C * Nat.card (I → ZMod N)) :
    ∃ bad : Finset (FullGrid I N),
      bad.card * N^2 ≤ (Fintype.card I + 1) * C * Nat.card (FullGrid I N) ∧
      ∀ x ∉ bad, x.2.1 ∉ B x.1 ∧ ∀ j, x.2.2 j ∉ B 0 := by
  let center := univ.filter (fun x : FullGrid I N => x.2.1 ∈ B x.1)
  let fixed := univ.filter (fun x : FullGrid I N => x.2.1 ∈ B 0)
  let rows := fun j : I => fixed.map (swapMixedRow (N := N) j).symm.toEmbedding
  refine ⟨center ∪ univ.biUnion rows, ?_, ?_⟩
  · have hfix : fixed.card * N^2 ≤ C * Nat.card (FullGrid I N) :=
      centerBad (fun _ => B 0) (fun _ => hb 0)
    have hr : (univ.biUnion rows).card * N^2 ≤
        Fintype.card I * (C * Nat.card (FullGrid I N)) := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      simp only [rows, card_map, sum_const, card_univ, smul_eq_mul, mul_assoc]
      exact Nat.mul_le_mul_left _ hfix
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [add_mul]
    exact (Nat.add_le_add (centerBad B hb) hr).trans (le_of_eq (by ring))
  · intro x hx
    refine ⟨fun h => hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)), ?_⟩
    intro j h
    apply hx
    refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,?_⟩)
    exact mem_map.mpr ⟨swapMixedRow j x, mem_filter.mpr ⟨mem_univ _,h⟩,
      (swapMixedRow j).symm_apply_apply x⟩

end
end Q484.Mixed
