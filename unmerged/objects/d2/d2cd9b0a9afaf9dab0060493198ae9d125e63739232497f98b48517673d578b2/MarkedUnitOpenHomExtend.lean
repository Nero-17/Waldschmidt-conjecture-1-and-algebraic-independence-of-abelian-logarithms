import Q484.HeightFull.SigmaExtensionOpen

namespace Q484.Height.MarkedUnit
variable {G B T : Type} [AddCommGroup G] [AddCommGroup B] [Infinite B] [AddCommGroup T]

theorem openHomExtend (p : G →+ B) (surj : Function.Surjective p)
    (bad : Set B) (finite : bad.Finite) (f : G → T)
    (law : ∀ x y, p x ∉ bad → p y ∉ bad → p (x+y) ∉ bad → f (x+y) = f x + f y) :
    ∃ F : G →+ T, ∀ x, p x ∉ bad → F x = f x := by
  have avoid (a b c : G) : ∃ z, p z ∉ bad ∧ p (a+z) ∉ bad ∧
      p (b+z) ∉ bad ∧ p (c+z) ∉ bad := by
    have ff (x : G) : ((fun t => p x + t) ⁻¹' bad).Finite :=
      finite.preimage (add_right_injective (p x)).injOn
    obtain ⟨t,ht⟩ := (finite.union ((ff a).union ((ff b).union (ff c)))).exists_notMem
    obtain ⟨z,rfl⟩ := surj t
    refine ⟨z,?_⟩
    simpa only [Set.mem_union,Set.mem_preimage,not_or,map_add] using ht
  have shift (x : G) : ∃ a, p a ∉ bad ∧ p (x+a) ∉ bad := by
    obtain ⟨a,h,k,_⟩ := avoid x x x
    exact ⟨a,h,k⟩
  choose a ha using shift
  let g := fun x => f (x+a x) - f (a x)
  have step (x u z : G) (hu : p u ∉ bad) (hxu : p (x+u) ∉ bad)
      (hz : p z ∉ bad) (hxz : p (x+z) ∉ bad) (he : p (x+u+z) ∉ bad) :
      f (x+u) - f u = f (x+z) - f z := by
    have e := law (x+u) z hxu hz he
    rw [add_right_comm x u z] at he e
    rw [law _ _ hxz hu he] at e
    exact sub_eq_sub_iff_add_eq_add.mpr e.symm
  have val (x u : G) (hu : p u ∉ bad) (hx : p (x+u) ∉ bad) :
      g x = f (x+u) - f u := by
    obtain ⟨z,hz,hxz,h1,h2⟩ := avoid x (x+a x) (x+u)
    exact (step x (a x) z (ha x).1 (ha x).2 hz hxz h1).trans
      (step x u z hu hx hz hxz h2).symm
  have add (x y : G) : g (x+y) = g x + g y := by
    obtain ⟨z,hz,hy,hxy,_⟩ := avoid y (x+y) y
    rw [val _ _ hz hxy, val y _ hz hy, val x _ hy (by rw [← add_assoc]; exact hxy), add_assoc]
    abel
  refine ⟨AddMonoidHom.mk' g add, fun x hx => ?_⟩
  change f (x+a x) - f (a x) = f x
  rw [law x _ hx (ha x).1 (ha x).2,add_sub_cancel_right]

#print axioms openHomExtend
end Q484.Height.MarkedUnit
