import Q484.Crystal.GenericPair

namespace Q484.HeightFull
open Filter

/-- On an irreducible algebraic curve, the equalizer condition follows from
closedness for separated targets (Stacks 01KM) and finiteness of proper
closed sets. Both that condition and regularity under translations are
explicit geometric inputs here. -/
theorem rankMilneProduct {A C : Type*} [AddCommGroup A] [Infinite A] [AddCommGroup C]
    (ι : A →+ C) (inj : Function.Injective ι) (f : AddMonoid.End A) (g : C → C)
    (regular : (C → C) → Prop)
    (shift : ∀ u, regular u → ∀ a b, regular (fun x => u (a+x)+b))
    (equalizer : ∀ u v, regular u → regular v → Set.Finite {x | u x = v x} ∨ u = v)
    (hg : regular g) (agree : ∀ᶠ x in cofinite, g (ι x) = ι (f x)) :
    ∃ G : AddMonoid.End C, (∀ x, G x = g x) ∧ ∀ x, G (ι x) = ι (f x) := by
  have extend (a : C) (h : ∀ᶠ x in cofinite, g (a + ι x) = g a + g (ι x)) :
      ∀ y, g (a+y) = g a + g y := by
    have hu : regular (fun x => g (a+x)) := by simpa using shift g hg a 0
    have hv : regular (fun x => g a + g x) := by
      simpa only [zero_add, add_comm _ (g a)] using shift g hg 0 (g a)
    rcases equalizer _ _ hu hv with fin | eq
    · have bad := fin.preimage (inj.injOn)
      obtain ⟨x,hx,hbad⟩ := (h.and bad.eventually_cofinite_notMem).exists
      exact (hbad hx).elim
    · exact fun y => congrFun eq y
  have shifted (x : A) : ∀ᶠ y in cofinite, g (ι (x+y)) = ι (f (x+y)) := by
    have fin : Set.Finite {z | ¬ g (ι z) = ι (f z)} := agree
    exact fin.preimage (show Function.Injective (fun y : A => x+y) from
      fun _ _ h => add_left_cancel h).injOn
  have rows : ∀ᶠ x in cofinite, ∀ y, g (ι x+y) = g (ι x) + g y := by
    filter_upwards [agree] with x hx
    apply extend
    filter_upwards [agree,shifted x] with y hy hxy
    rw [← map_add,hxy,hx,hy,map_add,map_add]
  have add (a b : C) : g (a+b) = g a + g b := by
    refine extend a ?_ b
    filter_upwards [rows] with x hx
    rw [add_comm a,hx,add_comm (g a)]
  have zero : g 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero (g 0)).trans h).symm
  refine ⟨⟨⟨g,zero⟩,add⟩,fun _ => rfl,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := (agree.and (shifted x)).exists
  rw [map_add,add,hy,map_add,map_add] at hxy
  exact add_right_cancel hxy

#print axioms rankMilneProduct
end Q484.HeightFull

