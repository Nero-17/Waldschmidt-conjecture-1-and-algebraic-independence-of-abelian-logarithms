import Q484.Crystal.TracePeriodPrimitive

namespace Q484.JointCrystal
open Q484.Crystal

theorem chainSigmaOdd (p : PeriodPair) (z : ℂ) :
    tracePeriodZeta p (-z) = -tracePeriodZeta p z :=
  trace_period_zeta_neg p z

#print axioms chainSigmaOdd
end Q484.JointCrystal
