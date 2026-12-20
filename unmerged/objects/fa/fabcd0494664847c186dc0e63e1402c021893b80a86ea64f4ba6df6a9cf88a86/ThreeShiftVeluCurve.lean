import Mathlib
namespace Q484.MixedSlots
open scoped PeriodPair

theorem threeShiftVeluCurve (L : PeriodPair) (a₂ z : ℂ) (hz : z ∉ L.lattice) :
    (℘'[L] z / 2)^2 = (℘[L] z-a₂/3)^3 + a₂*(℘[L] z-a₂/3)^2 +
      (a₂^2/3-L.g₂/4)*(℘[L] z-a₂/3) + (a₂^3/27-L.g₂*a₂/12-L.g₃/4) := by
  linear_combination (L.derivWeierstrassP_sq z hz) / 4

#print axioms threeShiftVeluCurve
end Q484.MixedSlots
