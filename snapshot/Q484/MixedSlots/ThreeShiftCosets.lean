import Mathlib

namespace Q484.MixedSlots

variable {G : Type*} [AddCommGroup G] (L L' : PeriodPair) (exp : ℂ →+ G)
  (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice) (H : AddSubgroup G)
  (wide : ∀ z, exp z ∈ H ↔ z ∈ L'.lattice) (r : H → ℂ)
  (hr : ∀ h, exp (r h) = h.val)

include ker wide hr in
theorem threeShiftCosets :
    ∃ e : (H × L.lattice) ≃ L'.lattice, ∀ h w, (e (h,w)).val = w.val - r h := by
  let shift : H × L.lattice → L'.lattice := fun p =>
    ⟨p.2.val - r p.1, (wide _).mp (by
      rw [map_sub, (ker _).mpr p.2.property, hr, zero_sub]
      exact H.neg_mem p.1.property)⟩
  let label : L'.lattice → H := fun u => ⟨-exp u.val, H.neg_mem ((wide _).mpr u.property)⟩
  let recover : L'.lattice → H × L.lattice := fun u =>
    (label u, ⟨u.val + r (label u), (ker _).mp (by
      rw [map_add, hr]
      exact add_neg_cancel (exp u.val))⟩)
  have left : Function.LeftInverse recover shift := by
    rintro ⟨h,w⟩
    have tag : label (shift (h,w)) = h := by
      apply Subtype.ext
      change -exp (w.val - r h) = h.val
      rw [map_sub, (ker _).mpr w.property, hr, zero_sub, neg_neg]
    refine Prod.ext tag (Subtype.ext ?_)
    change w.val - r h + r (label (shift (h,w))) = w.val
    rw [tag, sub_add_cancel]
  have right : Function.RightInverse recover shift := by
    intro u
    exact Subtype.ext (add_sub_cancel_right u.val (r (label u)))
  exact ⟨⟨shift, recover, left, right⟩, fun _ _ => rfl⟩

include ker wide hr in
theorem threeShiftAvoid {z : ℂ} (hz : z ∉ L'.lattice) :
    ∀ h, z + r h ∉ L.lattice := by
  intro h hm
  have add := (ker _).mpr hm
  rw [map_add, hr] at add
  apply hz
  apply (wide z).mp
  rw [eq_neg_of_add_eq_zero_left add]
  exact H.neg_mem h.property

#print axioms threeShiftCosets
#print axioms threeShiftAvoid
end Q484.MixedSlots
