import Q484.HeightDisk.LongW

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1300000

theorem inverseChartEquation (E : WeierstrassCurve K) (W : PowerSeries K)
    (hw : LongWEquation E W) :
    (W⁻¹)^2 = (W⁻¹)^3 + C E.a₁ * X * (W⁻¹)^2 + C E.a₂ * X^2 * (W⁻¹)^2 +
      C E.a₃ * X^3 * W⁻¹ + C E.a₄ * X^4 * W⁻¹ + C E.a₆ * X^6 := by
  unfold LongWEquation at hw
  have h0 : constantCoeff W = 1 := by rw [hw]; simp
  have hi := PowerSeries.mul_inv_cancel W (h0.trans_ne one_ne_zero)
  have h : W * (W⁻¹)^3 = (W⁻¹)^2 := by rw [pow_succ',← mul_assoc,hi,one_mul]
  have h' : W^2 * (W⁻¹)^3 = W⁻¹ := by
    rw [pow_two,mul_assoc,h,pow_two,← mul_assoc,hi,one_mul]
  have h'' : W^3 * (W⁻¹)^3 = 1 := by rw [← mul_pow,hi,one_pow]
  have hm := congrArg (fun U => U * (W⁻¹)^3) hw
  dsimp only at hm
  simp only [add_mul, mul_assoc, one_mul, h,h',h''] at hm
  simpa only [mul_assoc] using hm

theorem shiftedDerivative (A : PowerSeries K) (c : K) :
    X * derivative (A + C c * X^2) - 2 * (A + C c * X^2) =
      X * derivative A - 2 * A := by
  simp only [map_add,pow_two,Derivation.leibniz,smul_eq_mul,derivative_X,derivative_C]
  ring

#print axioms inverseChartEquation
end Q484.HeightDisk
