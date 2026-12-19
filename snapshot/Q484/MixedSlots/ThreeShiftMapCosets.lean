import Q484.MixedSlots.ThreeShiftCosets

namespace Q484.MixedSlots

theorem threeShiftMapCosets {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    (L L' : PeriodPair) (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (H : AddSubgroup A) (ι : A →+ G) (inj : Function.Injective ι)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val) :
    ∃ e : (H × L.lattice) ≃ L'.lattice, ∀ h w, (e (h,w)).val = w.val - r h := by
  let f : H → H.map ι := fun h => ⟨ι h.val, h.val, h.property, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  have rep (y : H.map ι) : exp (r (e.symm y)) = y.val := by
    rw [hr]
    exact congrArg Subtype.val (e.apply_symm_apply y)
  obtain ⟨c, hc⟩ := threeShiftCosets L L' exp ker (H.map ι) wide (fun y => r (e.symm y)) rep
  refine ⟨(Equiv.prodCongr e (Equiv.refl L.lattice)).trans c, ?_⟩
  intro h w
  change (c (e h,w)).val = w.val - r h
  rw [hc, e.symm_apply_apply]

#print axioms threeShiftMapCosets
end Q484.MixedSlots
