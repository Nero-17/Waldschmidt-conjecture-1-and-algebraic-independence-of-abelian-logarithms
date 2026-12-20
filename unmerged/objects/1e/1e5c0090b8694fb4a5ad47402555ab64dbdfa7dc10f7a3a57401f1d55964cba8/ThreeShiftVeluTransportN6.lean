import Q484.MixedSlots.ThreeShiftVeluFrame
namespace Q484.MixedSlots
open Q484.Crystal
open scoped PeriodPair
set_option maxHeartbeats 1800000

theorem threeShiftVeluTransportN6 {A G K : Type} [AddCommGroup A] [AddCommGroup G] [Field K]
    (L L' : PeriodPair) (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (H : AddSubgroup A) [Fintype H] [DecidableEq H] (ι : A →+ G) (inj : Function.Injective ι)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (j : K →+* ℂ) (a₂ : K) (X : A → K)
    (coords : ∀ h : H, h ≠ 0 → j (X h.val) = ℘[L] (r h) - j a₂ / 3)
    : ∃ η : L.lattice.toAddSubgroup →+ ℂ,
      (∀ z ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup,
        tracePeriodZeta L (z+w.val) = tracePeriodZeta L z + η w) ∧
      ∀ z ∉ L'.lattice, ∀ w : L.lattice.toAddSubgroup,
        tracePeriodZeta L' (z+w.val) = tracePeriodZeta L' z +
          (j (∑ h ∈ Finset.univ.erase (0:H), (X h.val + a₂ / 3))*w.val +
            Fintype.card H * η w) := by
  obtain ⟨η,shift⟩ := trace_period_quasi L (tracePeriodZeta L) (trace_period_zeta_deriv L)
  obtain ⟨η',shift'⟩ := trace_period_quasi L' (tracePeriodZeta L') (trace_period_zeta_deriv L')
  refine ⟨η,shift,?_⟩
  intro z hz w
  have hw : w.val ∈ L'.lattice := (wide _).mp (by
    rw [(ker _).mpr w.property]
    exact (H.map ι).zero_mem)
  let v : L'.lattice.toAddSubgroup := ⟨w.val,hw⟩
  have eq := threeShiftVeluFrame L L' exp ker H ι inj wide r hr j a₂ X coords
    w.val (η w) (η' v) w.property (fun u hu => shift u hu w) (fun u hu => shift' u hu v)
  exact (shift' z hz v).trans (congrArg (tracePeriodZeta L' z + ·) eq)

#print axioms threeShiftVeluTransportN6
end Q484.MixedSlots
