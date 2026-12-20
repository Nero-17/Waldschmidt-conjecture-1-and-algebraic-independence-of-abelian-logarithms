import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceResidueAdd
import Q484.Crystal.TraceSlopeCoordinate
import Q484.CrystalFull.JetLabelRestrict

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
theorem jetModelChordAdd {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {N : ℕ} (hn : 0 < N) (card : Nat.card {P : G // N • P = 0} = N^2)
    (f : G → H) (zero : f 0 = 0)
    (chord : ∀ x y, N • x = 0 → N • y = 0 → x ≠ 0 → y ≠ 0 →
      y ≠ x → y ≠ -x → f (x+y) = f x + f y) : JetLabelAdd N f := by
  intro x y hx hy
  by_cases nx : x = 0
  · simp [nx,zero]
  by_cases ny : y = 0
  · simp [ny,zero]
  by_cases bad : y = x ∨ y = -x
  · obtain ⟨t,ht,out⟩ := trace_slope_outside card x hx nx hn
    have mem : x ∈ AddSubgroup.zmultiples x := AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul x⟩
    have my : y ∈ AddSubgroup.zmultiples x :=
      bad.elim (fun e => e.symm ▸ mem) (fun e => e.symm ▸ (AddSubgroup.zmultiples x).neg_mem mem)
    have aux (a b : G) (ha : N • a = 0) (hb : N • b = 0)
        (ma : a ∈ AddSubgroup.zmultiples x) (mb : b ∉ AddSubgroup.zmultiples x) :
        f (a+b) = f a + f b := by
      by_cases h : a = 0
      · simp [h,zero]
      exact chord a b ha hb h (fun e => mb (e.symm ▸ (AddSubgroup.zmultiples x).zero_mem))
        (fun e => mb (e.symm ▸ ma)) (fun e => mb (e.symm ▸ (AddSubgroup.zmultiples x).neg_mem ma))
    have outside : y+t ∉ AddSubgroup.zmultiples x := by
      intro h
      apply out
      simpa using (AddSubgroup.zmultiples x).sub_mem h my
    suffices e : f (x+y) + f t = (f x + f y) + f t from add_right_cancel e
    rw [← aux (x+y) t (by rw [nsmul_add,hx,hy,add_zero]) ht
      ((AddSubgroup.zmultiples x).add_mem mem my) out,add_assoc,
      aux x (y+t) hx (by rw [nsmul_add,hy,ht,add_zero]) mem outside,
      aux y t hy ht my out,add_assoc]
  exact chord x y hx hy nx ny (fun h => bad (.inl h)) (fun h => bad (.inr h))
end Q484.CrystalFull
