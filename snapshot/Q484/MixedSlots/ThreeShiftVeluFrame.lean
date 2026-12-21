import Q484.MixedSlots.ThreeShiftVeluQuasi
import Q484.MixedSlots.ThreeShiftMapCosets
namespace Q484.MixedSlots
open Q484.Crystal
open scoped PeriodPair
set_option maxHeartbeats 1800000

theorem threeShiftVeluFrame {A G K : Type} [AddCommGroup A] [AddCommGroup G] [Field K]
    (L L' : PeriodPair) (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (H : AddSubgroup A) [Fintype H] [DecidableEq H] (ι : A →+ G) (inj : Function.Injective ι)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (j : K →+* ℂ) (a₂ : K) (X : A → K)
    (coords : ∀ h : H, h ≠ 0 → j (X h.val) = ℘[L] (r h) - j a₂ / 3)
    (lam η₀ η₁ : ℂ) (hl : lam ∈ L.lattice)
    (shift : ∀ z ∉ L.lattice, tracePeriodZeta L (z+lam) = tracePeriodZeta L z + η₀)
    (shift' : ∀ z ∉ L'.lattice, tracePeriodZeta L' (z+lam) = tracePeriodZeta L' z + η₁) :
    η₁ = j (∑ h ∈ Finset.univ.erase (0:H), (X h.val + a₂ / 3))*lam +
      Fintype.card H * η₀ := by
  obtain ⟨e,he⟩ := threeShiftMapCosets L L' exp ker H ι inj wide r hr
  have avoid (z : ℂ) (hz : z ∉ L'.lattice) (h : H) : z+r h ∉ L.lattice := by
    intro hx
    have hh := (ker _).mpr hx
    rw [map_add,hr] at hh
    apply hz
    apply (wide z).mp
    exact ⟨-h.val,H.neg_mem h.property,by rw [map_neg,← eq_neg_of_add_eq_zero_left hh]⟩
  have hl' := (wide lam).mp (by rw [(ker _).mpr hl]; exact (H.map ι).zero_mem)
  have h0 : r 0 ∈ L.lattice := (ker _).mp ((hr 0).trans (map_zero ι))
  have hz : ℘[L] (r 0) = 0 := L.weierstrassP_coe ⟨_,h0⟩
  rw [threeShiftVeluQuasi L L' r e he avoid lam η₀ η₁ hl' shift shift', map_sum]
  congr 2
  rw [← Finset.sum_erase_add Finset.univ (fun h => ℘[L] (r h)) (Finset.mem_univ 0),hz,add_zero]
  apply Finset.sum_congr rfl
  intro h hh
  rw [map_add,map_div₀,map_ofNat,coords h (Finset.mem_erase.mp hh).1,sub_add_cancel]

#print axioms threeShiftVeluFrame
end Q484.MixedSlots
