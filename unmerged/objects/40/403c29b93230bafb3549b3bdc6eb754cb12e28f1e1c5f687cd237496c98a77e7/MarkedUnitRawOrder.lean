import Q484.HeightFull.MarkedUnitRawPeriod
namespace Q484.Height.SigmaPeriods
open scoped Classical
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h
theorem raw_shift_order (x a : ℂ) :
    analyticOrderAt (fun z => S (z+a)) x = if S (x+a) = 0 then 1 else 0 := by
  have ha : AnalyticAt ℂ (fun z => S (z+a)) x :=
    (h.diff.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  split
  next hz =>
    apply ha.analyticOrderAt_eq_one.mpr
    refine ⟨hz,?_⟩
    simpa using h.simple (x+a) hz
  next hz => exact ha.analyticOrderAt_eq_zero.mpr hz

#check analyticOrderAt_mul
#check AnalyticAt.analyticOrderAt_mul
#check analyticOrderAt_eq_one_of_zero_of_deriv_ne_zero
#check analyticOrderAt_eq_one_iff
end Q484.Height.SigmaPeriods
