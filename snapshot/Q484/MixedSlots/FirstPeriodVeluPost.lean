import Q484.MixedSlots.FirstPeriodVeluDual

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

theorem firstPeriodVeluPost {D G T V U : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup T] [AddCommGroup V] [AddCommGroup U] (H : AddSubgroup D) [Fintype H]
    (ι : D →+ G) (inj : Function.Injective ι)
    (L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (exp' : ℂ →+ T) (sur' : Function.Surjective exp')
    (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (j : V →+ T) (hj : Function.Injective j) (φ : D →+ V)
    (compat : ∀ x z, exp z = ι x → exp' z = j (φ x))
    (a : Fin 4) (order : Fintype.card H = firstDenominator a ^ 2)
    (post : T ≃+ U) (vc : G →+ U) (uniform : ∀ z, vc (exp z) = post (exp' z)) :
    ∃ dual : U →+ G, (∀ x, dual (vc x) = firstDenominator a ^ 2 • x) ∧
      ∀ y, vc (dual y) = firstDenominator a ^ 2 • y := by
  obtain ⟨q,_,hq,_,_,_,d,left,right⟩ :=
    firstPeriodVeluDualActual H ι inj L' exp sur wide exp' sur' ker' j hj φ compat a order
  have eq (x : G) : vc x = post (q x) := by
    obtain ⟨z,rfl⟩ := sur x
    rw [hq,uniform]
  refine ⟨d.comp post.symm.toAddMonoidHom,?_,?_⟩
  · intro x
    change d (post.symm (vc x)) = _
    rw [eq,post.symm_apply_apply,left]
  · intro y
    change vc (d (post.symm y)) = _
    rw [eq,right,map_nsmul,post.apply_symm_apply]

#print axioms firstPeriodVeluPost
end Q484.MixedSlots
