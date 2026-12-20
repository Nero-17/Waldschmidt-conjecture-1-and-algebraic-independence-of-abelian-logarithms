import Q484.MixedSlots.ThreeShiftVelu
import Q484.MixedSlots.ThreeShiftCosets
import Q484.MixedSlots.ThreeShiftWide

namespace Q484.MixedSlots
open scoped PeriodPair

theorem threeShiftVeluCover {G : Type*} [AddCommGroup G] (L : PeriodPair) (exp : ℂ →+ G)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice) (H : AddSubgroup G) [Fintype H] [DecidableEq H]
    (r : H → ℂ) (hr : ∀ h, exp (r h) = h.val) :
    ∃ L' : PeriodPair, (∀ z, exp z ∈ H ↔ z ∈ L'.lattice) ∧
    ∀ z, exp z ∉ H → (∀ h, z + r h ∉ L.lattice) ∧
    ∀ a₂ : ℂ, ℘[L'] z - a₂/3 = (∑ h : H, (℘[L] (z+r h) - a₂/3)) -
      ∑ h ∈ Finset.univ.erase (0 : H), (℘[L] (r h) - a₂/3) ∧
    ℘'[L'] z / 2 = ∑ h : H, ℘'[L] (z+r h) / 2 := by
  obtain ⟨L',wide⟩ := threeShiftWide L exp ker H
  obtain ⟨e,he⟩ := threeShiftCosets L L' exp ker H wide r hr
  refine ⟨L',wide,fun z hz => ⟨threeShiftAvoid L L' exp ker H wide r hr (mt (wide z).mpr hz),?_⟩⟩
  intro a₂
  exact threeShiftVelu L L' r e he ((ker _).mp (hr 0)) a₂ z

#print axioms threeShiftVeluCover
end Q484.MixedSlots
