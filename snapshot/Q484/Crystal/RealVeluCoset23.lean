import Q484.Crystal.RealVeluBothCoordsN7

namespace Q484.Crystal.NeroFirstCopy
open scoped PeriodPair

theorem firstDeuringRealVeluCoset23 {D G : Type} [AddCommGroup D] [AddCommGroup G]
    (L L' : PeriodPair) (exp : ℂ →+ G)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : D →+ G) (inj : Function.Injective ι)
    (H : AddSubgroup D) (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val) :
    ∃ e : H × L.lattice ≃ L'.lattice, ∀ h w, (e (h,w)).val = w.val - r h := by
  have image (h : H) (w : L.lattice) : exp (w.val - r h) = -ι h.val := by
    rw [map_sub, (ker _).mpr w.property, hr, zero_sub]
  let f : H × L.lattice → L'.lattice := fun p =>
    ⟨p.2.val - r p.1, (wide _).mp
      ⟨-p.1.val, H.neg_mem p.1.property, (map_neg ι p.1.val).trans (image p.1 p.2).symm⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨h,w⟩ ⟨h',w'⟩ eq
      have eq' : w.val - r h = w'.val - r h' := congrArg Subtype.val eq
      have ne : -ι h.val = -ι h'.val :=
        (image h w).symm.trans ((congrArg exp eq').trans (image h' w'))
      have hi : ι h.val = ι h'.val := by
        simpa only [neg_neg] using congrArg Neg.neg ne
      have hh : h = h' := Subtype.ext (inj hi)
      subst h'
      have hw : w.val = w'.val := by
        simpa only [sub_add_cancel] using congrArg (fun t : ℂ => t + r h) eq'
      exact Prod.ext rfl (Subtype.ext hw)
    · intro z
      obtain ⟨x,hx,hxz⟩ := (wide z.val).mpr z.property
      let h : H := ⟨-x, H.neg_mem hx⟩
      have hn : ι h.val = -exp z.val := (map_neg ι x).trans (congrArg Neg.neg hxz)
      have hw : z.val + r h ∈ L.lattice := by
        apply (ker _).mp
        rw [map_add, hr, hn, add_neg_cancel]
      exact ⟨(h,⟨z.val + r h, hw⟩), Subtype.ext (add_sub_cancel_right z.val (r h))⟩
  exact ⟨Equiv.ofBijective f bij, fun _ _ => rfl⟩

#print axioms firstDeuringRealVeluCoset23
end Q484.Crystal.NeroFirstCopy
