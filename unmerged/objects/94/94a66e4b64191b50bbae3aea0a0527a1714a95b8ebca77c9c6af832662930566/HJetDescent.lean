import Q484.HeightFull.HJetMatch
import Q484.HeightGrid.HExp
namespace Q484.HeightGrid
open PowerSeries
variable {K L M : Type} [NormedField K] [NormedField L] [NormedField M]
    [CharZero K] [CharZero L]

theorem map_hExpSeries (f : K →+* L) (P : PowerSeries K) (h : constantCoeff P = 0) :
    PowerSeries.map f (hExpSeries P) = hExpSeries (PowerSeries.map f P) := by
  have h' : constantCoeff (PowerSeries.map f P) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, h, map_zero]
  ext n
  rw [coeff_map,hExpSeries_coeff h,hExpSeries_coeff h',map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_div₀,map_natCast,← map_pow,coeff_map]

theorem HJet.series_map {x y b : ℕ → K} {g : K} {u v w : ℕ → L}
    (a : HJet x y b g) (f : K →+* L) (a' : HJet u v w (f g))
    (hx : f (x 0) = u 0) (hy : f (y 0) = v 0) (hb : f (b 0) = w 0)
    (S : PowerSeries K) :
    PowerSeries.map f (S * hExpSeries (hJetKernel x (b 0))) =
      PowerSeries.map f S * hExpSeries (hJetKernel u (w 0)) := by
  rw [map_mul,map_hExpSeries f _ (hJetKernel_zero _ _),a.kernel_map f a' hx hy hb]

theorem series_transfer (f : K →+* L) (g : K →+* M) {A B : PowerSeries K}
    (e : PowerSeries.map f A = PowerSeries.map f B) :
    PowerSeries.map g A = PowerSeries.map g B := by
  have h : A = B := by
    ext n
    apply f.injective
    simpa only [coeff_map] using congrArg (coeff n) e
  rw [h]
#print axioms HJet.series_map
end Q484.HeightGrid
