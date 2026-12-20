import Q484.Crystal.ExceptionNeroFirstVeluBaseNative

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluBaseExplicit {G H P Q U V : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup U] [AddCommGroup V]
    (ex : ℂ →+ G) (ey : ℂ →+ H) (px : ℂ →+ P) (py : ℂ →+ Q)
    (tx : U ≃+ P) (ty : V ≃+ Q) (vc : U →+ V) (a : ℂ)
    (ox : Function.Surjective ex) (oy : Function.Surjective ey)
    (op : Function.Surjective px) (oq : Function.Surjective py)
    (kx : ∀ z, ex z = 0 ↔ px z = 0) (ky : ∀ z, ey z = 0 ↔ py z = 0)
    (uniform : ∀ z, vc (tx.symm (px z)) = ty.symm (py (a*z))) :
    ∃ base : G →+ H, (∀ z, base (ex z) = ey (a*z)) ∧ (∃ e : base.ker ≃+ vc.ker, ∀ x : base.ker, ∀ z : ℂ, ex z = x.val → tx (e x).val = px z) := by
  obtain ⟨u,hu⟩ := firstVeluBaseIdentify ex px ox op kx
  obtain ⟨v,hv⟩ := firstVeluBaseIdentify ey py oy oq ky
  let i := u.trans tx.symm
  let j := v.trans ty.symm
  let base := j.symm.toAddMonoidHom.comp (vc.comp i.toAddMonoidHom)
  have eq (x : G) : j (base x) = vc (i x) := j.apply_symm_apply _
  refine ⟨base,?_,?_⟩
  · intro z
    apply j.injective
    rw [eq]
    change vc (tx.symm (u (ex z))) = ty.symm (v (ey (a*z)))
    rw [hu,hv,uniform]
  · let e : base.ker ≃+ vc.ker := {
      toFun := fun x => ⟨i x.val,by
        change vc (i x.val) = 0
        rw [← eq,show base x.val = 0 from x.property,map_zero]⟩
      invFun := fun y => ⟨i.symm y.val,by
        change base (i.symm y.val) = 0
        apply j.injective
        rw [eq,i.apply_symm_apply,show vc y.val = 0 from y.property,map_zero]⟩
      left_inv := fun x => Subtype.ext (i.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (i.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add i x.val y.val) }
    refine ⟨e,?_⟩
    intro x z hz
    change tx (tx.symm (u x.val)) = px z
    rw [tx.apply_symm_apply, ← hz, hu]

#print axioms firstVeluBaseExplicit
end Q484.Crystal.NeroFirstCopy

