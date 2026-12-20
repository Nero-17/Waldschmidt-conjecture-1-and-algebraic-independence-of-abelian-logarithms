import Q484.HeightDisk.LongWDiff

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type*} [NormedField K]

theorem longInverseDiff (E : WeierstrassCurve K) (W : PowerSeries K)
    (hw : LongWEquation E W) :
    longField E W * (X * derivative W⁻¹ - 2 * W⁻¹) =
      -2 * W⁻¹ + C E.a₁ * X * W⁻¹ + C E.a₃ * X^3 := by
  have hc : constantCoeff W = 1 := by
    unfold LongWEquation at hw
    simpa using congrArg constantCoeff hw
  have hi := PowerSeries.mul_inv_cancel W (hc.trans_ne one_ne_zero)
  have hd := congrArg (fun A : PowerSeries K => derivative A) hi
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at hd
  have hn : W ≠ 0 := by
    intro h
    simp [h] at hc
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination longW_diff E W hw + longField E W * X * W * hd +
    ((-2 * longField E W + 2 - C E.a₁ * X) * W - longField E W * X * derivative W) * hi

end Q484.HeightDisk
