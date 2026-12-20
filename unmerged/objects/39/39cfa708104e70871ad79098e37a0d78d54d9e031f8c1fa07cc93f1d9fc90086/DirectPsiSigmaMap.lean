import Q484.HeightDisk.LongUnits

namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid PowerSeries
variable {K L : Type} [NormedField K] [NormedField L] [CharZero K] [CharZero L]
variable (f : K →+* L) (F : PowerSeries K)

theorem psiSigmaLog_map :
    PowerSeries.map f (sigmaLog F) = sigmaLog (PowerSeries.map f F) := by
  ext n
  simp only [sigmaLog, coeff_map, coeff_mk, apply_ite f, map_zero, map_div₀,
    map_neg, map_mul, map_natCast]

theorem psiSigma_map :
    PowerSeries.map f (sigmaSeries F) = sigmaSeries (PowerSeries.map f F) := by
  unfold sigmaSeries hExpSeries
  rw [PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' (sigmaLog_constantCoeff F)),
    PowerSeries.map_exp, psiSigmaLog_map]

#print axioms psiSigmaLog_map
#print axioms psiSigma_map
end Q484.Signed.Direct
