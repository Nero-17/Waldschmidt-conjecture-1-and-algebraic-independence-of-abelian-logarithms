import Mathlib

namespace Q484.Signed.Direct
variable {K L : Type*} [Field K] [Field L] (f : K →+* L) (u : PowerSeries K)

theorem psiUnit_map_one (h0 : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (PowerSeries.map f u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,h0,map_one]

theorem psiUnit_map_inv (h0 : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map f u⁻¹ = (PowerSeries.map f u)⁻¹ := by
  apply left_inv_eq_right_inv (a := PowerSeries.map f u)
  · rw [← map_mul, PowerSeries.inv_mul_cancel u (h0.trans_ne one_ne_zero), map_one]
  · exact PowerSeries.mul_inv_cancel _ ((psiUnit_map_one f u h0).trans_ne one_ne_zero)

#print axioms psiUnit_map_one
#print axioms psiUnit_map_inv
end Q484.Signed.Direct
