import Mathlib

namespace Q484.Crystal

/-- The reduction square on geometric points. Only the special fibre quotient
is identified with the target. Reduction itself need not be injective. -/
theorem exception_reduce_quotient {G H T : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup T]
    (r : G →+ H) (φ : H →+ T) (sur : Function.Surjective φ)
    (L : AddSubgroup G) (f : L ≃+ φ.ker) (hf : ∀ x, (f x).val = r x.val) :
    L.map r = φ.ker ∧
    ∃ q : G ⧸ L →+ H ⧸ φ.ker, ∃ e : H ⧸ φ.ker ≃+ T,
      (∀ x : G, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (r x)) ∧
      (∀ y : H, e (QuotientAddGroup.mk y) = φ y) ∧
      (∀ x : G, e (q (QuotientAddGroup.mk x)) = φ (r x)) := by
  have hk : L ≤ (φ.comp r).ker := by
    intro x hx
    change φ (r x) = 0
    have h : (f ⟨x,hx⟩).val = r x := hf _
    rw [← h]
    exact (f ⟨x,hx⟩).property
  have him : L.map r = φ.ker := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hk hx
    · intro hy
      obtain ⟨x,hx⟩ := f.surjective ⟨y,hy⟩
      exact ⟨x.val,x.property,(hf x).symm.trans (congrArg Subtype.val hx)⟩
  let e := QuotientAddGroup.quotientKerEquivOfSurjective φ sur
  let g := QuotientAddGroup.lift L (φ.comp r) hk
  let q := e.symm.toAddMonoidHom.comp g
  refine ⟨him,q,e,?_,fun _ => rfl,?_⟩
  · intro x
    change e.symm (e (QuotientAddGroup.mk (r x))) = _
    exact e.symm_apply_apply _
  · intro x
    change e (e.symm (φ (r x))) = _
    exact e.apply_symm_apply _

#print axioms exception_reduce_quotient
end Q484.Crystal
