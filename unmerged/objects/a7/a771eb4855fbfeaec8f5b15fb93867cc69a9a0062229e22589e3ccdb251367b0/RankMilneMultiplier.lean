import Mathlib

namespace Q484.HeightFull
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  (π : ℂ →+ H) (ι : G →+ H)

def rankMilneMultiplier : Subring ℂ where
  carrier := {a | ∃ f : AddMonoid.End G, ∀ z x, π z = ι x → π (a*z) = ι (f x)}
  zero_mem' := by
    refine ⟨0,fun z x _ => ?_⟩
    change π (0*z) = ι 0
    rw [zero_mul,map_zero,map_zero]
  one_mem' := by
    refine ⟨1,fun z x h => ?_⟩
    rw [one_mul]
    exact h
  neg_mem' := by
    rintro a ⟨f,hf⟩
    refine ⟨-f,fun z x h => ?_⟩
    change π (-a*z) = ι (-f x)
    rw [neg_mul,map_neg,map_neg,hf z x h]
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g,fun z x h => ?_⟩
    change π ((a+b)*z) = ι (f x + g x)
    rw [add_mul,map_add,map_add,hf z x h,hg z x h]
  mul_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f*g,fun z x h => ?_⟩
    rw [mul_assoc]
    exact hf _ _ (hg z x h)

variable (sur : Function.Surjective π) (inj : Function.Injective ι)

private noncomputable def rankMilneWitness (a : rankMilneMultiplier π ι) : AddMonoid.End G :=
  Classical.choose (show ∃ f : AddMonoid.End G, ∀ z x, π z = ι x →
    π ((a : ℂ)*z) = ι (f x) from a.property)

private theorem rankMilneWitness_apply (a : rankMilneMultiplier π ι) :
    ∀ z x, π z = ι x → π ((a : ℂ)*z) = ι (rankMilneWitness π ι a x) :=
  Classical.choose_spec (show ∃ f : AddMonoid.End G, ∀ z x, π z = ι x →
    π ((a : ℂ)*z) = ι (f x) from a.property)

include sur inj in
private theorem rankMilneWitness_eq (a : rankMilneMultiplier π ι) (f : AddMonoid.End G)
    (hf : ∀ z x, π z = ι x → π ((a : ℂ)*z) = ι (f x)) :
    rankMilneWitness π ι a = f := by
  ext x
  obtain ⟨z,hz⟩ := sur (ι x)
  exact inj ((rankMilneWitness_apply π ι a z x hz).symm.trans (hf z x hz))

noncomputable def rankMilneRep : rankMilneMultiplier π ι →+* AddMonoid.End G where
  toFun := rankMilneWitness π ι
  map_zero' := by
    apply rankMilneWitness_eq π ι sur inj
    intro z x _
    change π (0*z) = ι 0
    rw [zero_mul,map_zero,map_zero]
  map_one' := by
    apply rankMilneWitness_eq π ι sur inj
    intro z x h
    change π (1*z) = ι x
    rw [one_mul,h]
  map_add' a b := by
    apply rankMilneWitness_eq π ι sur inj
    intro z x h
    change π (((a : ℂ) + b)*z) = ι (rankMilneWitness π ι a x + rankMilneWitness π ι b x)
    rw [add_mul,map_add,map_add,rankMilneWitness_apply π ι a z x h,
      rankMilneWitness_apply π ι b z x h]
  map_mul' a b := by
    apply rankMilneWitness_eq π ι sur inj
    intro z x h
    change π (((a : ℂ) * b)*z) = _
    rw [mul_assoc]
    exact rankMilneWitness_apply π ι a _ _ (rankMilneWitness_apply π ι b z x h)

theorem rankMilneRep_apply (a : rankMilneMultiplier π ι) (z : ℂ) (x : G) (hz : π z = ι x) :
    π ((a : ℂ)*z) = ι (rankMilneRep π ι sur inj a x) :=
  rankMilneWitness_apply π ι a z x hz

theorem rankMilneRep_eq (a : rankMilneMultiplier π ι) (f : AddMonoid.End G)
    (hf : ∀ z x, π z = ι x → π ((a : ℂ)*z) = ι (f x)) :
    rankMilneRep π ι sur inj a = f :=
  rankMilneWitness_eq π ι sur inj a f hf

#print axioms rankMilneRep_apply
#print axioms rankMilneRep_eq
end Q484.HeightFull
