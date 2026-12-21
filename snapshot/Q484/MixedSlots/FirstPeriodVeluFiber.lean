import Q484.Crystal.TraceGeometricLaws

namespace Q484.MixedSlots

theorem firstPeriodVeluKernelCard {E D T : Type*} [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup T] (H : AddSubgroup E) [Fintype H]
    (r : E →+ D) (q : D →+ T) (hq : q.ker = H.map r)
    (sep : ∀ h : H, h ≠ 0 → r h.val ≠ 0) :
    Finite q.ker ∧ Nat.card q.ker = Nat.card H := by
  rw [hq]
  let f : H → H.map r := fun x => ⟨r x.val, x.val, x.property, rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have he : r x.val = r y.val := congrArg Subtype.val h
      apply sub_eq_zero.mp
      by_contra hne
      apply sep (x - y) hne
      change r (x.val - y.val) = 0
      rw [map_sub, he, sub_self]
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨Finite.of_surjective f bij.2,Nat.card_congr (Equiv.ofBijective f bij).symm⟩

theorem firstPeriodVeluFiber {G P : Type*} [AddCommGroup G] [AddCommGroup P]
    (q : G →+ P) (sur : Function.Surjective q) (y : P) :
    Nat.card {z // q z = y} = Nat.card q.ker := by
  obtain ⟨x,hx⟩ := sur y
  let e : {z // q z = y} ≃ q.ker :=
    { toFun := fun z => ⟨z.val - x, by
        change q (z.val - x) = 0
        rw [map_sub,z.property,hx,sub_self]⟩
      invFun := fun k => ⟨k.val + x, by
        rw [map_add,show q k.val = 0 from k.property,zero_add,hx]⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel z.val x)
      right_inv := fun k => Subtype.ext (add_sub_cancel_right k.val x) }
  exact Nat.card_congr e

theorem firstPeriodVeluFinrank {L : Type*} [Field L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    (q : V.Point →+ W.Point) (sur : Function.Surjective q)
    (p : W.FunctionField →ₐ[L] V.FunctionField)
    (fiber : letI := p.toRingHom.toAlgebra
      ∃ y : W.Point, Nat.card {z : V.Point // q z = y} =
        Module.finrank W.FunctionField V.FunctionField) :
    letI := p.toRingHom.toAlgebra
    Module.finrank W.FunctionField V.FunctionField = Nat.card q.ker := by
  letI := p.toRingHom.toAlgebra
  obtain ⟨y,hy⟩ := fiber
  exact hy.symm.trans (firstPeriodVeluFiber q sur y)

#print axioms firstPeriodVeluKernelCard
#print axioms firstPeriodVeluFinrank
end Q484.MixedSlots
