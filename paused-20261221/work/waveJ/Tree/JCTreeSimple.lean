import Mathlib

namespace Q484.Curve

/-- If the differentials of a family of local integrals span a system
without a base point at the origin, their least nonzero index is one. -/
theorem jcTreeSimple {K ι : Type*} [Field K]
    (integral : ι → PowerSeries K)
    (common : ∀ i, PowerSeries.coeff 0 (integral i) = 0)
    (free : ∃ ω ∈ Submodule.span K
      (Set.range fun i => PowerSeries.derivative (integral i)),
      PowerSeries.coeff 0 ω ≠ 0) :
    IsLeast {n : ℕ | ∃ i, PowerSeries.coeff n (integral i) ≠ 0} 1 := by
  constructor
  · change ∃ i, PowerSeries.coeff 1 (integral i) ≠ 0
    by_contra! h
    obtain ⟨ω, hω, hn⟩ := free
    apply hn
    have incl : Submodule.span K
        (Set.range fun i => PowerSeries.derivative (integral i)) ≤
        LinearMap.ker (PowerSeries.coeff (R := K) 0) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change PowerSeries.coeff 0 (PowerSeries.derivative (integral i)) = 0
      rw [PowerSeries.coeff_derivative]
      simp [h i]
    exact incl hω
  · rintro n ⟨i, hi⟩
    exact Nat.one_le_iff_ne_zero.mpr fun hn => hi (by rw [hn]; exact common i)

end Q484.Curve
