import Mathlib

namespace Q484.JointCrystal

/-- Transport an equality after clearing the Laurent poles, keeping
the marking and all formal translation variables. -/
theorem cm_transfer_cleared_series {K L M : Type*} [Field K] [Field L] [Field M]
    {σ : Type*} (arch : K →+* L) (localMap : K →+* M)
    (f g : MvPowerSeries σ K)
    (h : MvPowerSeries.map arch f = MvPowerSeries.map arch g) :
    MvPowerSeries.map localMap f = MvPowerSeries.map localMap g := by
  have e : f = g := by
    ext d
    apply arch.injective
    simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff d) h
  rw [e]

end Q484.JointCrystal
