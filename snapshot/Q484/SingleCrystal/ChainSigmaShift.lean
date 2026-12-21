import Q484.Crystal.TracePeriodPair
import Q484.Crystal.TracePeriodPrimitive

namespace Q484.Height.FW
open Q484.Crystal

theorem chainSigmaShift (p : PeriodPair)
    (odd : ∀ z : ℂ, z ∉ p.lattice → tracePeriodZeta p (-z) = -tracePeriodZeta p z)
    (a : ℂ) (ha : a ∈ p.lattice) (half : a / 2 ∉ p.lattice)
    (z : ℂ) (hz : z ∉ p.lattice) :
    tracePeriodZeta p (z + a) = tracePeriodZeta p z + 2 * tracePeriodZeta p (a / 2) := by
  obtain ⟨η, shift⟩ := trace_period_quasi p (tracePeriodZeta p) (trace_period_zeta_deriv p)
  have hn : -(a / 2) ∉ p.lattice := fun h => half (by simpa using p.lattice.neg_mem h)
  have h : tracePeriodZeta p (-(a / 2) + a) =
      tracePeriodZeta p (-(a / 2)) + η ⟨a,ha⟩ := shift _ hn ⟨a,ha⟩
  rw [show -(a / 2) + a = a / 2 by ring, odd _ half] at h
  have e : η ⟨a,ha⟩ = 2 * tracePeriodZeta p (a / 2) := by
    linear_combination -h
  exact (shift z hz ⟨a,ha⟩).trans (congrArg (tracePeriodZeta p z + ·) e)

theorem chainSigmaShiftDouble (p : PeriodPair)
    (odd : ∀ z : ℂ, z ∉ p.lattice → tracePeriodZeta p (-z) = -tracePeriodZeta p z)
    (ω : ℂ) (half : ω ∉ p.lattice) (ha : 2 * ω ∈ p.lattice)
    (z : ℂ) (hz : z ∉ p.lattice) :
    tracePeriodZeta p (z + 2 * ω) = tracePeriodZeta p z + 2 * tracePeriodZeta p ω := by
  have e : 2 * ω / 2 = ω := by ring
  simpa only [e] using chainSigmaShift p odd (2 * ω) ha (by rwa [e]) z hz

#print axioms chainSigmaShift
#print axioms chainSigmaShiftDouble
end Q484.Height.FW
