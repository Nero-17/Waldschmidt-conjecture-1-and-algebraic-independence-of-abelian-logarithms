import Q484.MixedSlots.ThreeShiftSlotOrderN7
namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftLedgerFiberN7 {N d : ℕ} [NeZero N] (slot : Fin 2 ↪ Fin d)
    (p : ZMod N × ZMod N) :
    (Finset.univ.filter fun x : Multiplicative (Fin d → ZMod N) =>
      (x.toAdd (slot 0), x.toAdd (slot 1)) = p).card * N^2 =
        Fintype.card (Multiplicative (Fin d → ZMod N)) := by
  let G := Multiplicative (Fin d → ZMod N)
  let read : G → ZMod N × ZMod N := fun x => (x.toAdd (slot 0), x.toAdd (slot 1))
  let fill : G → ZMod N × ZMod N → G := fun x a => Multiplicative.ofAdd
    (fun j => if j = slot 0 then a.1 else if j = slot 1 then a.2 else x.toAdd j)
  have ne : slot 1 ≠ slot 0 := slot.injective.ne (by decide)
  have get (x : G) (a : ZMod N × ZMod N) : read (fill x a) = a := by
    simp [read, fill, ne]
  have overwrite (x : G) (a b : ZMod N × ZMod N) : fill (fill x a) b = fill x b := by
    apply Multiplicative.toAdd.injective
    funext j
    by_cases h : j = slot 0 <;> by_cases h' : j = slot 1 <;> simp [fill,h,h']
  have same (x : G) : fill x (read x) = x := by
    apply Multiplicative.toAdd.injective
    funext j
    by_cases h : j = slot 0
    · subst j
      simp [fill,read]
    by_cases h' : j = slot 1
    · subst j
      simp [fill,read,ne]
    simp [fill,h,h']
  let S := Finset.univ.filter fun x : G => read x = p
  let e : (↥S × (ZMod N × ZMod N)) ≃ G :=
    { toFun := fun u => fill u.1.val u.2
      invFun := fun x => (⟨fill x p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, get x p⟩⟩, read x)
      left_inv := by
        rintro ⟨x,a⟩
        refine Prod.ext (Subtype.ext ?_) (get x.val a)
        change fill (fill x.val a) p = x.val
        have hx : read x.val = p := (Finset.mem_filter.mp x.property).2
        rw [overwrite, ← hx, same]
      right_inv := by
        intro x
        change fill (fill x p) (read x) = x
        rw [overwrite, same] }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, ZMod.card, ← sq] at h
  exact h

theorem threeShiftLedgerIrregularN7 {ι : Type} [Fintype ι] {N d : ℕ} [NeZero N]
    (slot : ι → Fin 2 ↪ Fin d) :
    (Finset.univ.filter fun x : Multiplicative (Fin d → ZMod N) =>
      ∃ i, (x.toAdd (slot i 0), x.toAdd (slot i 1)) = 0).card * N^2 ≤
        Fintype.card ι * Fintype.card (Multiplicative (Fin d → ZMod N)) := by
  let bad := fun i => Finset.univ.filter fun x : Multiplicative (Fin d → ZMod N) =>
    (x.toAdd (slot i 0), x.toAdd (slot i 1)) = 0
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card (t := Finset.univ.biUnion bad) ?_)).trans ?_
  · intro x hx
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  have eq (i : ι) : (bad i).card * N^2 = Fintype.card (Multiplicative (Fin d → ZMod N)) := threeShiftLedgerFiberN7 (slot i) 0
  simp only [eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, le_refl]

#print axioms threeShiftLedgerFiberN7
#print axioms threeShiftLedgerIrregularN7
end Q484.MixedSlots

