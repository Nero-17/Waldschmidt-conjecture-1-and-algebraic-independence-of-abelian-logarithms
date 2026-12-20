import Mathlib
namespace Q484.JointCrystal
theorem chainRootSectionDivisible {A B F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup F] [DivisibleBy F ℤ]
    (pr : B →+ A) (κ : pr.ker ≃+ F) (sur : Function.Surjective pr)
    (a : A) (b : B) (ha : addOrderOf a = 0) (hb : pr b = a) :
    ∃ s : A →+ B, (∀ x, pr (s x) = x) ∧ s a = b := by
  let j : pr.ker × ℤ →+ B := {
    toFun := fun p => p.1.val + p.2 • b
    map_zero' := by simp
    map_add' := by intro x y; simp [add_smul]; abel }
  have inj : Function.Injective j := by
    rintro ⟨x,m⟩ ⟨y,n⟩ he
    change x.val + m • b = y.val + n • b at he
    have hm := congrArg pr he
    have px : pr x.val = 0 := x.property
    have py : pr y.val = 0 := y.property
    rw [map_add,map_add,px,py,map_zsmul,map_zsmul,hb,zero_add,zero_add] at hm
    have hd : (addOrderOf a : ℤ) ∣ m - n :=
      addOrderOf_dvd_iff_zsmul_eq_zero.mpr (by rw [sub_smul,hm,sub_self])
    rw [ha,Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at hd
    subst n
    exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
  let q := κ.toAddMonoidHom.comp (AddMonoidHom.fst pr.ker ℤ)
  obtain ⟨r,hr⟩ := (Module.Baer.of_divisible F).injective.out j.toIntLinearMap inj q.toIntLinearMap
  let t : B →+ B := AddMonoidHom.id B - pr.ker.subtype.comp (κ.symm.toAddMonoidHom.comp r.toAddMonoidHom)
  have kt (u : pr.ker) : t u.val = 0 := by
    have h : r (u.val + (0:ℤ) • b) = κ u := hr (u,0)
    rw [zero_smul,add_zero] at h
    change u.val - (κ.symm (r u.val)).val = 0
    rw [h,κ.symm_apply_apply,sub_self]
  have eq (x y : B) (h : pr x = pr y) : t x = t y := by
    rw [← sub_eq_zero,← map_sub]
    exact kt ⟨x-y,by change pr (x-y) = 0; rw [map_sub,h,sub_self]⟩
  choose u hu using sur
  let s : A →+ B := {
    toFun := fun x => t (u x)
    map_zero' := (eq _ 0 (by rw [hu,map_zero])).trans (map_zero t)
    map_add' := fun x y => (eq _ (u x + u y) (by rw [hu,map_add,hu,hu])).trans (map_add t _ _) }
  refine ⟨s,?_,?_⟩
  · intro x
    change pr (u x - (κ.symm (r (u x))).val) = x
    rw [map_sub,hu,show pr (κ.symm (r (u x))).val = 0 from (κ.symm _).property,sub_zero]
  · have h : r ((0 : pr.ker).val + (1 : ℤ) • b) = κ 0 := hr (0,1)
    simp only [AddSubgroup.coe_zero,one_smul,zero_add,map_zero] at h
    refine (eq (u a) b ((hu a).trans hb.symm)).trans ?_
    change b - (κ.symm (r b)).val = b
    rw [h,map_zero,AddSubgroup.coe_zero,sub_zero]
#print axioms chainRootSectionDivisible
end Q484.JointCrystal
