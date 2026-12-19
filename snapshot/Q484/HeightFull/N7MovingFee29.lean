import Q484.HeightFull.N7BadUnion25
import Q484.HeightFull.N7PairMoving29

namespace Q484.HeightFull
open Finset
open scoped Classical

theorem n7MovingFee29 {I U : Type} [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)] {d N : ℕ} [NeZero N] {R : ℝ}
    (moving lost : U → Finset (Multiplicative (Fin d → ZMod N))) :
    let total := Fintype.card (Multiplicative (Fin d → ZMod N))
    let cost := Fintype.card I + 2 + 2 * ∑ i, Fintype.card (J i)
    (∀ u, (moving u).card ≤ cost * (total / N^2)) →
    cost * ⌊R⌋₊^40 ≤ N^2 →
    (∀ u, (lost u).card * ⌊R⌋₊^40 ≤ total - cost * ⌊R⌋₊^40 * (total / N^2)) →
    ∀ u, (moving u ∪ lost u).card * ⌊R⌋₊^40 ≤ total := by
  classical
  intro total cost rows budget extra u
  have paid : cost * ⌊R⌋₊^40 * (total / N^2) ≤ total := by
    refine (Nat.mul_le_mul_right _ budget).trans ?_
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have movingFee := Nat.mul_le_mul_right (⌊R⌋₊^40) (rows u)
  rw [mul_right_comm cost] at movingFee
  refine (Nat.mul_le_mul_right _ (card_union_le (moving u) (lost u))).trans ?_
  rw [Nat.add_mul]
  exact (Nat.add_le_add movingFee (extra u)).trans_eq (Nat.add_sub_of_le paid)

#print axioms n7MovingFee29

open Q484.HeightGrid Q484.Height Q484.Crystal

theorem n7MovingFeeActual29 {I J U B : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (Q : I → B) (mark : ∀ i, K i → B) (R : ℝ)
    (lost : U → Finset (Multiplicative (Fin d → ZMod N))) :
    let total := Fintype.card (Multiplicative (Fin d → ZMod N))
    let cost := Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)
    let point := fun (y : Multiplicative (Fin d → ZMod N)) (i : I) =>
      (y.toAdd (e.symm (.inl ()))).val • Q i +
        (β.symm (-(rank61SingleSamplePair e (.inl i) y.toAdd))).val
    cost * ⌊R⌋₊^40 ≤ N^2 →
    (∀ u, (lost u).card * ⌊R⌋₊^40 ≤ total - cost * ⌊R⌋₊^40 * (total / N^2)) →
    ∃ except : U → Finset (Multiplicative (Fin d → ZMod N)),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ total) ∧
      ∀ u y, y ∉ except u → y ∉ lost u ∧
        (∀ i, point y i ≠ 0 ∧ ∀ k, point y i ≠ mark i k ∧ point y i ≠ -mark i k) ∧
        ∀ j : Fin 2, rank61SingleSamplePair e (.inr j) y.toAdd ≠ 0 := by
  classical
  intro total cost point budget extra
  have base : cost * (total / N^2) * ⌊R⌋₊^40 ≤ total := by
    rw [mul_right_comm cost]
    refine (Nat.mul_le_mul_right _ budget).trans ?_
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨moving, rows, _, avoid⟩ := n7PairMoving29 e β Q mark R base
  refine ⟨fun u => moving ∪ lost u,
    n7MovingFee29 (J := K) (R := R) (fun _ => moving) lost (fun _ => rows) budget extra, ?_⟩
  intro u y hy
  exact ⟨fun h => hy (mem_union_right _ h), avoid y (fun h => hy (mem_union_left _ h))⟩

#print axioms n7MovingFeeActual29
end Q484.HeightFull
