import Q484.MixedSlots.FirstVeluTraceLong

namespace Q484.MixedSlots

theorem firstVeluTraceCosets {D G : Type*} [AddCommGroup D] [AddCommGroup G]
    (L T : PeriodPair) (a : ℂ) (ha : a ≠ 0)
    (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (H : AddSubgroup D) (ι : D →+ G) (inj : Function.Injective ι)
    (wide : ∀ z, exp z ∈ H.map ι ↔ a * z ∈ T.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val) :
    r 0 ∈ L.lattice ∧ ∃ e : (H × L.lattice) ≃ T.lattice,
      ∀ h w, (e (h,w)).val = a * (w.val - r h) := by
  refine ⟨(ker _).mp (by rw [hr]; exact map_zero ι), ?_⟩
  let shift : H × L.lattice → T.lattice := fun p =>
    ⟨a * (p.2.val - r p.1), (wide _).mp (by
      rw [map_sub, (ker _).mpr p.2.property, hr, zero_sub]
      exact (H.map ι).neg_mem ⟨p.1.val, p.1.property, rfl⟩)⟩
  have bij : Function.Bijective shift := by
    constructor
    · rintro ⟨h,w⟩ ⟨i,v⟩ eq
      have hsub : w.val - r h = v.val - r i :=
        mul_left_cancel₀ ha (congrArg Subtype.val eq)
      have tag := congrArg exp hsub
      rw [map_sub, map_sub, (ker _).mpr w.property, (ker _).mpr v.property,
        hr, hr, zero_sub, zero_sub] at tag
      have same : h = i := Subtype.ext (inj (neg_injective tag))
      subst i
      refine Prod.ext rfl (Subtype.ext ?_)
      simpa only [sub_add_cancel] using congrArg (fun z : ℂ => z + r h) hsub
    · intro u
      have hu : a * (u.val / a) = u.val := mul_div_cancel₀ _ ha
      have mem : exp (u.val / a) ∈ H.map ι := (wide _).mpr (by rw [hu]; exact u.property)
      obtain ⟨h,hh,he⟩ := (H.map ι).neg_mem mem
      let i : H := ⟨h, hh⟩
      have hw : u.val / a + r i ∈ L.lattice := by
        apply (ker _).mp
        rw [map_add, hr, show ι i.val = -exp (u.val / a) from he, add_neg_cancel]
      refine ⟨(i, ⟨_, hw⟩), Subtype.ext ?_⟩
      change a * (u.val / a + r i - r i) = u.val
      rw [add_sub_cancel_right, hu]
  exact ⟨Equiv.ofBijective shift bij, fun _ _ => rfl⟩

#print axioms firstVeluTraceCosets
end Q484.MixedSlots
