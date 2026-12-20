import Q484.HeightFull.HJetDescent
namespace Q484.HeightGrid
open PowerSeries
variable {K L M : Type} [NormedField K] [NormedField L] [NormedField M] [CharZero K] [CharZero L]
    (f : K →+* L) (g : K →+* M) (T U R S A B : PowerSeries K)

theorem chord_transfer (xr yr slope : K)
    (h : C 2 * (X^2*C (f xr) - PowerSeries.map f A) *
      (PowerSeries.map f T * PowerSeries.map f U) =
      PowerSeries.map f S * (PowerSeries.map f B - X^3*C (f yr) -
        C (2*f slope)*X*(X^2*C (f xr) - PowerSeries.map f A)) * PowerSeries.map f R) :
    C 2 * (X^2*C (g xr) - PowerSeries.map g A) *
      (PowerSeries.map g T * PowerSeries.map g U) =
      PowerSeries.map g S * (PowerSeries.map g B - X^3*C (g yr) -
        C (2*g slope)*X*(X^2*C (g xr) - PowerSeries.map g A)) * PowerSeries.map g R := by
  have he : PowerSeries.map f (C 2 * (X^2*C xr - A) * (T*U)) =
      PowerSeries.map f (S * (B - X^3*C yr - C (2*slope)*X*(X^2*C xr - A)) * R) := by
    simpa only [map_mul,map_sub,map_pow,map_ofNat,PowerSeries.map_C,PowerSeries.map_X] using h
  simpa only [map_mul,map_sub,map_pow,map_ofNat,PowerSeries.map_C,PowerSeries.map_X] using series_transfer f g he

theorem opposite_transfer (xt : K)
    (h : PowerSeries.map f T * PowerSeries.map f U =
      PowerSeries.map f S * PowerSeries.map f S * (PowerSeries.map f A - X^2*C (f xt))) :
    PowerSeries.map g T * PowerSeries.map g U =
      PowerSeries.map g S * PowerSeries.map g S * (PowerSeries.map g A - X^2*C (g xt)) := by
  have he : PowerSeries.map f (T*U) = PowerSeries.map f (S*S*(A-X^2*C xt)) := by
    simpa only [map_mul,map_sub,map_pow,map_ofNat,PowerSeries.map_C,PowerSeries.map_X] using h
  simpa only [map_mul,map_sub,map_pow,map_ofNat,PowerSeries.map_C,PowerSeries.map_X] using series_transfer f g he
#print axioms chord_transfer
#print axioms opposite_transfer
end Q484.HeightGrid
