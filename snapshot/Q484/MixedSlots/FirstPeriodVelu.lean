import Q484.CrystalFull.Deuring72VeluQuotient

namespace Q484.MixedSlots

theorem firstPeriodVelu {D G T V : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup T] [AddCommGroup V] (H : AddSubgroup D) [Fintype H]
    (ι : D →+ G) (inj : Function.Injective ι)
    (L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (exp' : ℂ →+ T) (sur' : Function.Surjective exp')
    (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (j : V →+ T) (hj : Function.Injective j) (φ : D →+ V)
    (compat : ∀ x z, exp z = ι x → exp' z = j (φ x)) :
    ∃ q : G →+ T, Function.Surjective q ∧ (∀ z, q (exp z) = exp' z) ∧
      q.comp ι = j.comp φ ∧ q.ker = H.map ι ∧ φ.ker = H ∧
      Nat.card q.ker = Fintype.card H ∧ Nat.card φ.ker = Fintype.card H := by
  obtain ⟨q,hs,hq,hk,hr⟩ := Q484.CrystalFull.deuring72_velu_quotient
    H ι inj L' exp sur wide exp' sur' ker'
  have comm : q.comp ι = j.comp φ := by
    ext x
    obtain ⟨z,hz⟩ := sur (ι x)
    change q (ι x) = j (φ x)
    exact (congrArg q hz.symm).trans ((hq z).trans (compat x z hz))
  have geom : φ.ker = H := by
    rw [← hr, comm]
    ext x
    change φ x = 0 ↔ j (φ x) = 0
    rw [← map_zero j, hj.eq_iff]
  refine ⟨q,hs,hq,comm,hk,geom,?_,by rw [geom, Nat.card_eq_fintype_card]⟩
  rw [hk, ← Nat.card_eq_fintype_card]
  let f : H → H.map ι := fun x => ⟨ι x.val,x.val,x.property,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (inj (congrArg Subtype.val h))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

#print axioms firstPeriodVelu
end Q484.MixedSlots
