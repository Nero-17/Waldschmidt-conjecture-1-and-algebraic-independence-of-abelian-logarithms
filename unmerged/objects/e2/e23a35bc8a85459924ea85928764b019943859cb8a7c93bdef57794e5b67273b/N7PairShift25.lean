import Q484.HeightFull.N7RowFees23
import Q484.HeightFull.Rank61SingleSample

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Finset
open scoped Classical

theorem n7PairShift25 {I J : Type} {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (i : I ⊕ Fin 2)
    (z : ZMod N → ZMod N × ZMod N)
    (bad : Finset (Multiplicative (Fin d → ZMod N)))
    (hit : ∀ y ∈ bad, rank61SingleSamplePair e i y.toAdd = z (y.toAdd (e.symm (.inl ())))) :
    bad.card ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2 := by
  classical
  let shift : Multiplicative (Fin d → ZMod N) × (ZMod N × ZMod N) → (Fin d → ZMod N) :=
    fun p => (p.1.toAdd : Fin d → ZMod N) + rank61SingleShift e p.2
  have read (y : Fin d → ZMod N) (v : ZMod N × ZMod N) :
      rank61SingleSamplePair e i (y + rank61SingleShift e v) =
        rank61SingleSamplePair e i y + v := by
    have h : rank61SingleSamplePair e i (y + rank61SingleShift e v) =
        rank61SingleSamplePair e i y + rank61SingleSamplePair e i (rank61SingleShift e v) := by
      cases i <;> rfl
    exact h.trans (congrArg (rank61SingleSamplePair e i y + ·) (rank61SingleShift_pair e v i))
  have inj : Set.InjOn shift (↑(bad ×ˢ (univ : Finset (ZMod N × ZMod N))) :
      Set (Multiplicative (Fin d → ZMod N) × (ZMod N × ZMod N))) := by
    rintro ⟨y,v⟩ hy ⟨w,u⟩ hw he
    have h : (y.toAdd : Fin d → ZMod N) + rank61SingleShift e v =
        (w.toAdd : Fin d → ZMod N) + rank61SingleShift e u := he
    have r := congrArg (rank61SingleSamplePair e i) h
    rw [read, read, hit y (mem_product.mp hy).1, hit w (mem_product.mp hw).1] at r
    have scalar := congrFun h (e.symm (.inl ()))
    have fixed (a : ZMod N × ZMod N) :
        rank61SingleShift e a (e.symm (.inl ())) = 0 := by
      simp [rank61SingleShift]
    simp only [Pi.add_apply, fixed, add_zero] at scalar
    rw [scalar] at r
    have vu : v = u := add_left_cancel r
    subst u
    have same : (y.toAdd : Fin d → ZMod N) = w.toAdd := add_right_cancel h
    exact Prod.ext (show y = w from same) rfl
  have bound := card_le_univ ((bad ×ˢ (univ : Finset (ZMod N × ZMod N))).image shift)
  rw [card_image_of_injOn inj, card_product, card_univ, Fintype.card_prod,
    ZMod.card, ← pow_two] at bound
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin d → ZMod N) ≃
    (Fin d → ZMod N))]
  exact (Nat.le_div_iff_mul_le (pow_pos (NeZero.pos N) 2)).mpr bound

#print axioms n7PairShift25
end Q484.HeightFull

