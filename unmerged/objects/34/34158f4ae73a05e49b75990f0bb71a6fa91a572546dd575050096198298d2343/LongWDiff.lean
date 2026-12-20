import Q484.HeightDisk.LongW
import Q484.HeightDisk.LongField

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type*} [NormedField K]

theorem longW_diff (E : WeierstrassCurve K) (W : PowerSeries K)
    (hw : LongWEquation E W) :
    longField E W * (-(2 : PowerSeries K) * W - X * derivative W) =
      -2 * W + C E.a₁ * X * W + C E.a₃ * X^3 * W^2 := by
  unfold LongWEquation at hw
  have hd := congrArg (fun A : PowerSeries K => derivative A) hw
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, derivative_C, derivative_X, Derivation.map_one_eq_zero] at hd
  unfold longField
  simp only [map_mul, map_ofNat]
  linear_combination -X * hd

#print axioms longW_diff
end Q484.HeightDisk
