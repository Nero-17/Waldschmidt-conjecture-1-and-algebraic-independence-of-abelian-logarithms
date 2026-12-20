import Q484.HeightDisk.SigmaLog
import Q484.HeightDisk.ScaledXY

namespace Q484.HeightDisk
open PowerSeries
noncomputable section
variable {K : Type*} [NormedField K]

def zetaSeries (F : PowerSeries K) := 1 + X * derivative (sigmaLog F)
def scaledZeta (F : PowerSeries K) (a : K) := C a⁻¹ * rescale a (zetaSeries F)

theorem zetaSeries_linear (F : PowerSeries K) : coeff 1 (zetaSeries F) = 0 := by
  rw [zetaSeries, map_add, coeff_succ_X_mul, coeff_derivative]
  simp [sigmaLog_linear]

theorem scaledZeta_linear (F : PowerSeries K) (a : K) : coeff 1 (scaledZeta F a) = 0 := by
  rw [scaledZeta, coeff_C_mul, coeff_rescale, zetaSeries_linear, mul_zero, mul_zero]

variable [CharZero K]

theorem zetaSeries_eq (F : PowerSeries K) (h0 : constantCoeff F = 1) (h1 : coeff 1 F = 0) :
    X * derivative (zetaSeries F) - zetaSeries F = -F := by
  simp only [zetaSeries, map_add, Derivation.map_one_eq_zero, Derivation.leibniz,
    smul_eq_mul, derivative_X]
  linear_combination sigmaLog_eq F (by rw [coeff_zero_eq_constantCoeff, h0]) h1

theorem scaledZeta_eq (F : PowerSeries K) (a : K) (ha : a ≠ 0)
    (h0 : constantCoeff F = 1) (h1 : coeff 1 F = 0) :
    X * derivative (scaledZeta F a) - scaledZeta F a = -C a * scaledX F a := by
  have hr : rescale a X = C a * X := by
    ext n
    by_cases hn : n = 1 <;> simp [coeff_rescale, coeff_C_mul, coeff_X, hn]
  have hz := congrArg (rescale a) (zetaSeries_eq F h0 h1)
  rw [map_sub, map_mul, hr, map_neg] at hz
  have hi : C a * C (a^2)⁻¹ = C a⁻¹ := by
    rw [← map_mul, show a * (a^2)⁻¹ = a⁻¹ by field_simp]
  rw [scaledX, neg_mul, ← mul_assoc, hi]
  simp only [scaledZeta, Derivation.leibniz, smul_eq_mul, derivative_C, derivative_rescale]
  linear_combination C a⁻¹ * hz

#print axioms zetaSeries_linear
#print axioms scaledZeta_linear
#print axioms zetaSeries_eq
#print axioms scaledZeta_eq
end
end Q484.HeightDisk
