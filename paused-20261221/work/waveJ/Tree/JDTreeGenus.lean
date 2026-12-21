import JCTreeSimple

namespace Q484.Curve

/-- In the Abel–Jacobi case the dimension formula at V = 0 gives the
whole canonical system. Its nonvanishing section detects a simple zero. -/
theorem jdTreeGenus {K ι : Type*} [Field K]
    (integral : ι → PowerSeries K)
    (common : ∀ i, PowerSeries.coeff 0 (integral i) = 0)
    (canonical : Submodule K (PowerSeries K)) [FiniteDimensional K canonical]
    (regular : ∀ i, PowerSeries.derivative (integral i) ∈ canonical)
    (fullRank : Module.finrank K (Submodule.span K
      (Set.range fun i => PowerSeries.derivative (integral i))) =
      Module.finrank K canonical)
    (free : ∃ ω ∈ canonical, PowerSeries.coeff 0 ω ≠ 0) :
    IsLeast {n : ℕ | ∃ i, PowerSeries.coeff n (integral i) ≠ 0} 1 := by
  apply jcTreeSimple integral common
  have incl : Submodule.span K
      (Set.range fun i => PowerSeries.derivative (integral i)) ≤ canonical := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact regular i
  rw [Submodule.eq_of_le_of_finrank_eq incl fullRank]
  exact free

end Q484.Curve
