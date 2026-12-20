import Q484.HeightFull.SigmaExtensionIso
namespace Q484.Height.SigmaExtension
variable {A L G : Type} [AddCommGroup A] [Infinite A] [Field L] [AddCommGroup G]
  (E : SigmaExtension A L) (b : A) (inc : Additive Lˣ →+ G) (p : G →+ A)
  (inj : Function.Injective inc) (ker : p.ker = inc.range)
  (bad : Set A) (fin : bad.Finite) (s : A → G)
  (sec : ∀ a, a ∉ bad → p (s a) = a)
  (law : ∀ a c, a ∉ bad → c ∉ bad → a+c ∉ bad → s a + s c = s (a+c) + inc (E.μ a c b))

include fin sec law inj ker in
theorem patch_coeff :
    ∃ r : G → Additive Lˣ, (∀ m, r (inc m) = m) ∧
      (∀ y z, r (y+z) = r y + r z + E.μ (p y) (p z) b) ∧
      (∀ a, a ∉ bad → r (s a) = 0) := by
  classical
  have avoid (a : A) : ∀ᶠ t in Filter.cofinite, a + t ∉ bad :=
    by
      apply Filter.eventually_cofinite.mpr
      simp only [not_not]
      exact (fin.preimage (add_right_injective a).injOn)
  have good : ∀ᶠ t in Filter.cofinite, t ∉ bad := by
      apply Filter.eventually_cofinite.mpr
      simp only [not_not]
      exact fin
  let F := fun a t => s (a+t) - s t + inc (E.μ a t b)
  have step (a t d : A) (ht : t ∉ bad) (ha : a+t ∉ bad) (hd : d ∉ bad)
      (hs : t+d ∉ bad) (h : a+(t+d) ∉ bad) : F a (t+d) = F a t := by
    have u := eq_sub_of_add_eq (law t d ht hd hs).symm
    have v := eq_sub_of_add_eq (law (a+t) d ha hd (by rwa [add_assoc])).symm
    have e := congrArg inc (E.assoc a t d b)
    rw [map_add,map_add] at e
    dsimp only [F]
    rw [eq_sub_of_add_eq' e.symm,← add_assoc a t d,v,u]
    abel
  choose t ht using fun a => (good.and (avoid a)).exists
  let f := fun a => F a (t a)
  have agree (a z : A) (hz : z ∉ bad) (ha : a+z ∉ bad) : f a = F a z := by
    have sub (x : A) : ∀ᶠ y in Filter.cofinite, y-x ∉ bad :=
      by
      apply Filter.eventually_cofinite.mpr
      simp only [not_not]
      exact (fin.preimage (show Function.Injective (fun y => y-x) from fun _ _ h => sub_left_inj.mp h).injOn)
    obtain ⟨w,hw,hw',hu,hv⟩ := (good.and ((avoid a).and ((sub (t a)).and (sub z)))).exists
    have move (x : A) (hx : x ∉ bad) (hx' : a+x ∉ bad) (hd : w-x ∉ bad) : F a w = F a x := by
      simpa only [add_sub_cancel] using step a x (w-x) hx hx' hd
        (by simpa only [add_sub_cancel] using hw) (by simpa only [add_sub_cancel] using hw')
    exact (move _ (ht a).1 (ht a).2 hu).symm.trans (move _ hz ha hv)
  have onS (a : A) (ha : a ∉ bad) : f a = s a := by
    dsimp only [f,F]
    rw [eq_sub_of_add_eq (law a _ ha (ht a).1 (ht a).2).symm]
    abel
  have pf (a : A) : p (f a) = a := by
    dsimp only [f,F]
    rw [map_add,projection_inc inc p ker,map_sub,sec _ (ht a).2,sec _ (ht a).1,add_zero,add_sub_cancel_right]
  have add (a c : A) : f a + f c = f (a+c) + inc (E.μ a c b) := by
    obtain ⟨z,hz,hc,ha⟩ := (good.and ((avoid c).and (avoid (a+c)))).exists
    rw [agree a (c+z) hc (by rwa [← add_assoc]),agree c z hz hc,agree (a+c) z hz ha]
    have e := congrArg inc (E.assoc a c z b)
    rw [map_add,map_add] at e
    dsimp only [F]
    rw [eq_sub_of_add_eq' e.symm,← add_assoc a c z]
    abel
  have zero : f 0 = 0 := by
    have h := add 0 0
    rw [E.zero,map_zero,zero_add,add_zero] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have ex (y : G) : ∃ m, inc m = y - f (p y) := by
    change y - f (p y) ∈ inc.range
    rw [← ker,AddMonoidHom.mem_ker,map_sub,pf,sub_self]
  choose r hr using ex
  refine ⟨r,fun m => inj ?_,fun y z => inj ?_,fun a ha => inj ?_⟩
  · rw [hr,projection_inc inc p ker,zero,sub_zero]
  · rw [hr,map_add p,map_add inc,map_add inc,hr,hr,eq_sub_of_add_eq (add (p y) (p z)).symm]
    abel
  · rw [hr,sec _ ha,onS _ ha,sub_self,map_zero]
#print axioms patch_coeff
end Q484.Height.SigmaExtension
