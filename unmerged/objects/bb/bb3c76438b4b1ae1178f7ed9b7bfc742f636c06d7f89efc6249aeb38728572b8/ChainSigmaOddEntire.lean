import Q484.SingleCrystal.ChainSigmaOdd
import Q484.Crystal.TracePeriodPair

namespace Q484.Height.FW
open Q484.Crystal Q484.JointCrystal Filter

theorem chainSigmaOddEntire (L : PeriodPair) (S : ℂ → ℂ)
    (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (log : ∀ z ∉ L.lattice, deriv S z / S z = tracePeriodZeta L z) :
    ∀ z, S (-z) = -S z := by
  have nz (z : ℂ) (hz : z ∉ L.lattice) := mt (zeros z).mp hz
  have dr (z : ℂ) (hz : z ∉ L.lattice) :
      HasDerivAt (fun t => S (-t) / S t) 0 z := by
    have hn : -z ∉ L.lattice := by simpa using hz
    have a := nz z hz
    have b := nz _ hn
    have e : deriv S z / S z + deriv S (-z) / S (-z) = 0 := by
      rw [log z hz, log _ hn, chainSigmaOdd, add_neg_cancel]
    field_simp at e
    have dl := ((diff (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg).div
      (diff z).hasDerivAt a
    convert dl using 1
    · rfl
    change 0 = (deriv S (-z) * (-1) * S z - S (-z) * deriv S z) / S z ^ 2
    field_simp
    linear_combination e
  obtain ⟨c,hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (trace_period_connected L) (f := fun t => S (-t) / S t)
    (fun z hz => (dr z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (dr z hz).deriv)
  have eq (z : ℂ) : S (-z) = c * S z := by
    by_cases hz : z ∈ L.lattice
    · rw [(zeros _).mpr (L.lattice.neg_mem hz),(zeros _).mpr hz,mul_zero]
    exact (div_eq_iff (nz z hz)).mp (hc z hz)
  have ee := ((diff (-0)).hasDerivAt.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg).unique
    (((diff 0).hasDerivAt.const_mul c).congr_of_eventuallyEq (Eventually.of_forall eq))
  simp only [neg_zero,one,mul_one,one_mul] at ee
  intro z
  rw [eq,← ee,neg_one_mul]

#print axioms chainSigmaOddEntire
end Q484.Height.FW
