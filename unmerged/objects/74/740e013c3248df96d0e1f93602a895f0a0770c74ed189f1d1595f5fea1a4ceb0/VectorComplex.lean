import Q484.Crystal.TracePeriodPair

namespace Q484.HeightFull
open Q484.Crystal
open scoped PeriodPair

theorem vectorComplex (L : PeriodPair) (B : ℂ → ℂ → ℂ) (ζ : ℂ → ℂ)
    (vertical : ∀ z ∉ L.lattice, ∀ t, B z t = B z 0 + t)
    (inv : ∀ z ∉ L.lattice, B (-z) 0 = -B z 0)
    (oddζ : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (horizontal : ∀ z ∉ L.lattice, HasDerivAt (fun w => B w 0) (℘[L] z) z)
    (dz : ∀ z ∉ L.lattice, HasDerivAt ζ (-℘[L] z) z)
    (z t : ℂ) (hz : z ∉ L.lattice) : B z t = t - ζ z := by
  have hd : ∀ w ∉ L.lattice, HasDerivAt (fun u => B u 0 + ζ u) 0 w := by
    intro w hw
    simpa only [add_neg_cancel, Pi.add_def] using (horizontal w hw).add (dz w hw)
  obtain ⟨c,hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (trace_period_connected L) (f := fun u => B u 0 + ζ u)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun {w} hw => (hd w hw).deriv)
  have hn : -z ∉ L.lattice := by simpa using hz
  have e : B z 0 + ζ z = B (-z) 0 + ζ (-z) := (hc z hz).trans (hc (-z) hn).symm
  rw [inv z hz, oddζ z hz] at e
  rw [vertical z hz t]
  linear_combination e / 2

#print axioms vectorComplex
end Q484.HeightFull

