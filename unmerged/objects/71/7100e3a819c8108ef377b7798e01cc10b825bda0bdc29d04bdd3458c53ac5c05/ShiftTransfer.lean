import Q484.HeightFull.HJetBridge
namespace Q484.HeightGrid
open PowerSeries
variable {K L M : Type} [NormedField K] [NormedField L] [NormedField M] [CharZero K] [CharZero L]

def ShiftPair (x y : K) (U V F B : PowerSeries K) : Prop :=
  (X^2*C x-F)^2*(X^2*(U+C x)+F) = (X^3*C y-B)^2*C (1/4) ∧
  (X^2*C x-F)*X*(V+C y)=(X^3*C y-B)*(C x-U)

theorem shift_transfer (f : K →+* L) (g : K →+* M) (x y : K) (U V F B : PowerSeries K)
    (h : ShiftPair (f x) (f y) (PowerSeries.map f U) (PowerSeries.map f V)
      (PowerSeries.map f F) (PowerSeries.map f B)) :
    ShiftPair (g x) (g y) (PowerSeries.map g U) (PowerSeries.map g V)
      (PowerSeries.map g F) (PowerSeries.map g B) := by
  have e : PowerSeries.map f ((X^2*C x-F)^2*(X^2*(U+C x)+F)) =
      PowerSeries.map f ((X^3*C y-B)^2*C (1/4)) := by
    simpa only [map_mul,map_add,map_sub,map_pow,map_div₀,map_one,map_ofNat,
      PowerSeries.map_C,PowerSeries.map_X] using h.1
  have d : PowerSeries.map f ((X^2*C x-F)*X*(V+C y)) =
      PowerSeries.map f ((X^3*C y-B)*(C x-U)) := by
    simpa only [map_mul,map_add,map_sub,map_pow,PowerSeries.map_C,PowerSeries.map_X] using h.2
  unfold ShiftPair
  simpa only [map_mul,map_add,map_sub,map_pow,map_div₀,map_one,map_ofNat,
    PowerSeries.map_C,PowerSeries.map_X] using And.intro (series_transfer f g e) (series_transfer f g d)
#print axioms shift_transfer
end Q484.HeightGrid
