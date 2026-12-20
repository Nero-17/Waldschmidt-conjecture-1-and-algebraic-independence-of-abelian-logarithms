import Q484.HeightFull.HJetDescent
import Q484.HeightDisk.LongUnits
import Q484.HeightDisk.JetExists

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L : Type} [NormedField K] [NormedField L] [CharZero K] [CharZero L]
    (f : K →+* L)

theorem series_inverse_map (P : PowerSeries K) :
    PowerSeries.map f P⁻¹ = (PowerSeries.map f P)⁻¹ := by
  ext n
  rw [coeff_map]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv,coeff_inv]
    have he : constantCoeff (PowerSeries.map f P) = f (constantCoeff P) := by
      rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    rw [he]
    split_ifs with h
    · exact map_inv₀ f _
    simp only [map_mul,map_neg,map_inv₀,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · rw [map_mul,ih x.2 hx,coeff_map]
    · exact map_zero f

theorem series_derivative_map (F : PowerSeries K) :
    PowerSeries.map f (derivative F) = derivative (PowerSeries.map f F) := by
  ext n
  simp only [coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]

theorem series_y_map (F : PowerSeries K) :
    PowerSeries.map f (ySeries F) = ySeries (PowerSeries.map f F) := by
  simp only [ySeries,map_sub,map_mul,map_X,map_C,map_inv₀,map_ofNat,series_derivative_map]

theorem series_s_map (F : PowerSeries K) :
    PowerSeries.map f (sSeries F) = sSeries (PowerSeries.map f F) := by
  rw [sSeries,map_mul,series_inverse_map,series_y_map,sSeries]

theorem series_log_map (F : PowerSeries K) :
    PowerSeries.map f (sigmaLog F) = sigmaLog (PowerSeries.map f F) := by
  ext n
  rw [coeff_map,sigmaLog,sigmaLog,coeff_mk,coeff_mk]
  split_ifs
  · exact map_zero f
  · rw [map_div₀,map_neg,map_mul,map_natCast,map_natCast,coeff_map]

theorem series_scalar_map (F : PowerSeries K) :
    PowerSeries.map f (scalarSeries F) = scalarSeries (PowerSeries.map f F) := by
  rw [scalarSeries,map_mul,series_s_map,series_inverse_map,sigmaSeries,
    map_hExpSeries f _ (sigmaLog_constantCoeff _), series_log_map,scalarSeries,sigmaSeries]

theorem longX_map (A T : PowerSeries K) (b₂ : K) :
    PowerSeries.map f (longX A T b₂) =
      longX (PowerSeries.map f A) (PowerSeries.map f T) (f b₂) := by
  have h : PowerSeries.map f (longSeries A T) =
      longSeries (PowerSeries.map f A) (PowerSeries.map f T) := by
    ext n
    rw [coeff_map,longSeries,longSeries,coeff_mk,coeff_mk,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← map_pow,coeff_map,coeff_map]
  simp only [longX,map_add,map_mul,map_pow,map_X,map_C,map_div₀,map_ofNat,series_inverse_map,h]

#print axioms series_scalar_map
#print axioms longX_map
end Q484.HeightDisk
