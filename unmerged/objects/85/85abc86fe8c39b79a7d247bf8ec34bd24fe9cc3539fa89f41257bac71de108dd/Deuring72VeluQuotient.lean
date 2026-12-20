import Q484.MixedSlots.ThreeShiftWide

namespace Q484.CrystalFull

theorem deuring72_velu_quotient {D G T : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup T] (H : AddSubgroup D) (ι : D →+ G) (inj : Function.Injective ι)
    (L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (exp' : ℂ →+ T) (sur' : Function.Surjective exp')
    (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice) :
    ∃ q : G →+ T, Function.Surjective q ∧ (∀ z, q (exp z) = exp' z) ∧
      q.ker = H.map ι ∧ (q.comp ι).ker = H := by
  choose r hr using sur
  have same (z w : ℂ) (h : exp z = exp w) : exp' z = exp' w := by
    apply sub_eq_zero.mp
    rw [← map_sub,ker',← wide,map_sub,h,sub_self]
    exact (H.map ι).zero_mem
  let q : G →+ T :=
    { toFun := fun P => exp' (r P)
      map_zero' := (same (r 0) 0 ((hr 0).trans (map_zero exp).symm)).trans (map_zero exp')
      map_add' := fun P Q => by
        rw [← map_add]
        exact same _ _ (by rw [hr,map_add,hr,hr]) }
  have com (z : ℂ) : q (exp z) = exp' z := same _ _ (hr (exp z))
  have eq (P : G) : q P = 0 ↔ P ∈ H.map ι := by
    change exp' (r P) = 0 ↔ P ∈ H.map ι
    rw [ker', ← wide, hr]
  refine ⟨q,?_,com,?_,?_⟩
  · intro t
    obtain ⟨z,rfl⟩ := sur' t
    exact ⟨exp z,com z⟩
  · ext P
    exact eq P
  · ext P
    change q (ι P) = 0 ↔ P ∈ H
    rw [eq]
    constructor
    · rintro ⟨x,hx,he⟩
      exact (inj he) ▸ hx
    · exact fun hp => ⟨P,hp,rfl⟩

#print axioms deuring72_velu_quotient
end Q484.CrystalFull
