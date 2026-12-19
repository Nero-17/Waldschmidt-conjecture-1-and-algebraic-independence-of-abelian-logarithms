import Q484.Crystal.ExceptionNeroFirstVeluBaseLift

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluBaseIdentify {G P : Type*} [AddCommGroup G] [AddCommGroup P]
    (ex : ℂ →+ G) (px : ℂ →+ P) (ox : Function.Surjective ex)
    (op : Function.Surjective px) (kx : ∀ z, ex z = 0 ↔ px z = 0) :
    ∃ u : G ≃+ P, ∀ z, u (ex z) = px z := by
  obtain ⟨f,hf⟩ := firstVeluBaseLift ex px 1 ox
    (fun z hz => by rw [one_mul]; exact (kx z).mp hz)
  have eq (z : ℂ) : f (ex z) = px z := by simpa using (hf z).symm
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨z,hz⟩ := ox (x-y)
      have he : px z = 0 := by rw [← eq, hz, map_sub, h, sub_self]
      exact sub_eq_zero.mp (hz.symm.trans ((kx z).mpr he))
    · intro y
      obtain ⟨z,rfl⟩ := op y
      exact ⟨ex z,eq z⟩
  exact ⟨AddEquiv.ofBijective f bij,eq⟩

theorem firstVeluBaseNative {G H P Q U V : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup U] [AddCommGroup V]
    (ex : ℂ →+ G) (ey : ℂ →+ H) (px : ℂ →+ P) (py : ℂ →+ Q)
    (tx : U ≃+ P) (ty : V ≃+ Q) (vc : U →+ V) (a : ℂ)
    (ox : Function.Surjective ex) (oy : Function.Surjective ey)
    (op : Function.Surjective px) (oq : Function.Surjective py)
    (kx : ∀ z, ex z = 0 ↔ px z = 0) (ky : ∀ z, ey z = 0 ↔ py z = 0)
    (uniform : ∀ z, vc (tx.symm (px z)) = ty.symm (py (a*z))) :
    ∃ base : G →+ H, (∀ z, base (ex z) = ey (a*z)) ∧ Nonempty (base.ker ≃ vc.ker) := by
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
  · exact ⟨{
      toFun := fun x => ⟨i x.val,by
        change vc (i x.val) = 0
        rw [← eq,show base x.val = 0 from x.property,map_zero]⟩
      invFun := fun y => ⟨i.symm y.val,by
        change base (i.symm y.val) = 0
        apply j.injective
        rw [eq,i.apply_symm_apply,show vc y.val = 0 from y.property,map_zero]⟩
      left_inv := fun x => Subtype.ext (i.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (i.apply_symm_apply y.val) }⟩

#print axioms firstVeluBaseNative
end Q484.Crystal.NeroFirstCopy
