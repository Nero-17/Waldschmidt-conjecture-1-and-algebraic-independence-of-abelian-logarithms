import Q484.HeightFull.CommonFrame

namespace Q484.Signed.Direct
open Q484.HeightDisk
variable {K L : Type} [NormedField K] [NormedField L] (f : K →+* L) (F : PowerSeries K)

theorem psiY_map : PowerSeries.map f (ySeries F) = ySeries (PowerSeries.map f F) :=
  series_y_map f F

theorem psiS_map : PowerSeries.map f (sSeries F) = sSeries (PowerSeries.map f F) :=
  series_s_map f F

#print axioms psiY_map
#print axioms psiS_map
end Q484.Signed.Direct
