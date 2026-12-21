import Q484.HeightDisk.InverseChart
import Q484.HeightDisk.Rescale
import Q484.HeightDisk.LongInverseDiff
import Q484.HeightDisk.LongSquare
import Q484.HeightFull.NormalizedXUnique

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1500000

theorem longX_equation (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) :
    let F := longX W⁻¹ T E.b₂
    constantCoeff F = 1 ∧
    (X * derivative F - 2 * F)^2 =
      4 * F^3 - C (E.c₄/12) * X^4 * F - C (E.c₆/216) * X^6 := by
  have hw0 : constantCoeff W = 1 := by
    unfold LongWEquation at hw
    rw [hw]
    simp
  have hz : constantCoeff (X*T) = 0 := by simp
  have cc (g : PowerSeries K) : constantCoeff (subst (X*T) g) = constantCoeff g :=
    constantCoeff_subst_of_constantCoeff_zero hz g
  have ht : constantCoeff T = 1 := by
    have h := congrArg (coeff 0) hflow
    rw [coeff_derivative,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,
      cc] at h
    simpa [longField] using h
  constructor
  · rw [longX,longSeries_subst,map_add,map_mul,map_mul,
      cc]
    simp [constantCoeff_inv,hw0,ht]
  · apply rescaleEquation _ _ _ _ _ _ ht hflow (rescaleX W⁻¹ T E.b₂ ht)
    rw [shiftedDerivative,longInverseDiff E W hw]
    exact longSquare E X W⁻¹ (inverseChartEquation E W hw)

theorem longX_equation_map {L : Type} [Field L] [CharZero L] (f : L →+* K)
    (g₂ g₃ : L) (A : PowerSeries L) (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (hg₂ : f g₂ = E.c₄/12) (hg₃ : f g₃ = E.c₆/216)
    (h0 : constantCoeff A = 1)
    (ha : (X * derivative A - 2 * A)^2 = 4*A^3 - C g₂*X^4*A - C g₃*X^6) :
    PowerSeries.map f A = longX W⁻¹ T E.b₂ := by
  obtain ⟨hc,he⟩ := longX_equation E W T hw hflow
  apply Q484.Height.normalizedX_map f g₂ g₃ A _ h0 hc ha
  rw [hg₂,hg₃]
  exact he

#print axioms longX_equation
#print axioms longX_equation_map
end Q484.HeightDisk
