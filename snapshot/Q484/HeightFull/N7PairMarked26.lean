import Q484.HeightFull.N7PairShift25
import Q484.HeightFull.Rank61DeleteSingle

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Finset
open scoped Classical

theorem n7PairMarked26 {I J B : Type} [AddCommGroup B] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (i : I)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (Q mark : B)
    (bad : Finset (Multiplicative (Fin d → ZMod N)))
    (hit : ∀ y ∈ bad,
      let a := (y.toAdd (e.symm (.inl ()))).val
      let p := a • Q + (β.symm (-(rank61SingleSamplePair e (.inl i) y.toAdd))).val
      p = mark ∨ p = -mark) :
    bad.card ≤ 2 * (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) := by
  classical
  let read : ZMod N → (ZMod N × ZMod N) → B :=
    fun a z => a.val • Q + (β.symm (-z)).val
  let point := fun y : Multiplicative (Fin d → ZMod N) =>
    read (y.toAdd (e.symm (.inl ()))) (rank61SingleSamplePair e (.inl i) y.toAdd)
  have single (b : B) : (bad.filter fun y => point y = b).card ≤
      Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2 := by
    let z : ZMod N → ZMod N × ZMod N := fun a =>
      if h : ∃ v, read a v = b then Classical.choose h else 0
    apply n7PairShift25 e (.inl i) z
    intro y hy
    have h : point y = b := (mem_filter.mp hy).2
    let a := y.toAdd (e.symm (.inl ()))
    have ex : ∃ v, read a v = b := ⟨rank61SingleSamplePair e (.inl i) y.toAdd, h⟩
    have hz : read a (z a) = b := by
      unfold z
      rw [dif_pos ex]
      exact Classical.choose_spec ex
    have eq : read a (rank61SingleSamplePair e (.inl i) y.toAdd) = read a (z a) :=
      h.trans hz.symm
    unfold read at eq
    exact neg_injective (β.symm.injective (Subtype.ext (add_left_cancel eq)))
  have cover : bad ⊆ (bad.filter fun y => point y = mark) ∪
      (bad.filter fun y => point y = -mark) := by
    intro y hy
    rcases hit y hy with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (single mark) (single (-mark))))

#print axioms n7PairMarked26
end Q484.HeightFull
