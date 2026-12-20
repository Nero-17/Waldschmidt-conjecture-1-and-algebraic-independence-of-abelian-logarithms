import Q484.HeightDisk.ValueScale
import Q484.HeightDisk.YSeries

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
noncomputable section
variable {K : Type*} [NormedField K] [CharZero K]

def scaledX (F : PowerSeries K) (a : K) := C (a^2)⁻¹ * rescale a F
def scaledY (F : PowerSeries K) (a : K) := C ((-2 : K)/a^3) * rescale a (ySeries F)

theorem hValue_scaledX (F : PowerSeries K) (a : K) :
    hValue (scaledX F a) 1 = (a^2)⁻¹ * hValue F a := by
  rw [← hValue_rescale a F, scaledX, hValue, hValue, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [coeff_C_mul, mul_assoc]

theorem hValue_scaledY (F : PowerSeries K) (a : K) :
    hValue (scaledY F a) 1 = (-2/a^3) * hValue (ySeries F) a := by
  rw [← hValue_rescale a (ySeries F), scaledY, hValue, hValue, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [coeff_C_mul, mul_assoc]

theorem scaledXY {F : PowerSeries K} {a g₂ g₃ : K} (ha : a ≠ 0)
    (h0 : constantCoeff F = 1)
    (he : (X * derivative F - 2 * F)^2 = 4 * F^3 - C g₂ * X^4 * F - C g₃ * X^6) :
    constantCoeff (scaledX F a) = 1/a^2 ∧ constantCoeff (scaledY F a) = -2/a^3 ∧
    X * derivative (scaledX F a) - 2 * scaledX F a = C a * scaledY F a ∧
    scaledY F a ^ 2 = 4 * scaledX F a ^ 3 - C g₂ * X^4 * scaledX F a - C g₃ * X^6 := by
  have hn : C a ≠ 0 := fun h => ha (by simpa using congrArg constantCoeff h)
  have hx : C a ^ 2 * scaledX F a = rescale a F := by
    rw [scaledX, ← mul_assoc, ← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha),
      map_one, one_mul]
  have hy : C a ^ 3 * scaledY F a = rescale a (X * derivative F - 2 * F) := by
    have h : (-2 : PowerSeries K) * ySeries F = X * derivative F - 2 * F := by
      have hi : (2 : PowerSeries K) * C (2 : K)⁻¹ = 1 := by
        simpa only [map_mul, map_ofNat, map_one] using congrArg (C (R := K)) (mul_inv_cancel₀ (show (2 : K) ≠ 0 by norm_num))
      unfold ySeries
      linear_combination (X * derivative F) * hi
    rw [← h, map_mul, map_neg, map_ofNat, scaledY, ← mul_assoc, ← map_pow, ← map_mul,
      mul_div_cancel₀ _ (pow_ne_zero 3 ha), map_neg, map_ofNat]
  have hr : rescale a X = C a * X := by
    ext n
    by_cases hn' : n = 1 <;> simp [coeff_rescale, coeff_C_mul, coeff_X, hn']
  refine ⟨by simp [scaledX, h0], by simp [scaledY, ySeries, h0], ?_, ?_⟩
  · have hd := congrArg derivative hx
    simp only [Derivation.leibniz, smul_eq_mul, derivative_rescale, ← map_pow C,
      derivative_C, mul_zero, add_zero, zero_add] at hd
    rw [map_pow] at hd
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_sub]
    calc
      _ = X * (C a ^ 2 * derivative (scaledX F a)) - 2 * (C a ^ 2 * scaledX F a) := by ring
      _ = C a ^ 3 * scaledY F a := by
        rw [hd, hx, hy, map_sub, map_mul, hr, map_mul, map_ofNat]
        ring
      _ = _ := by ring
  · have hh := congrArg (rescale a) he
    rw [map_pow, ← hy] at hh
    simp only [map_sub, map_mul, map_pow, map_ofNat, hr, rescale_constant, ← hx] at hh
    apply mul_left_cancel₀ (pow_ne_zero 6 hn)
    linear_combination hh

#print axioms scaledXY
#print axioms hValue_scaledX
#print axioms hValue_scaledY
end
end Q484.HeightDisk

