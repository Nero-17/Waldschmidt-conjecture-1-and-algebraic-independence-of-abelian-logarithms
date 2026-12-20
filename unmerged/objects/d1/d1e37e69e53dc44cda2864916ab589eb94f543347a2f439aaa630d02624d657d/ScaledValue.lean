import Q484.HeightDisk.ScaledXY
import Q484.HeightDisk.ValueChordRing

namespace Q484.HeightDisk
open Q484.HeightGrid PowerSeries
variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem scaledValue (F : PowerSeries K) (a b : K)
    (hFa : F ∈ valueRing a) (hYa : ySeries F ∈ valueRing a)
    (hFb : F ∈ valueRing b) (hYb : ySeries F ∈ valueRing b)
    (hFab : F ∈ valueRing (a+b)) (hYab : ySeries F ∈ valueRing (a+b))
    (hx : (scaledY F a-scaledY F b)^2 =
      4*(scaledX F (a+b)+scaledX F a+scaledX F b)*(scaledX F a-scaledX F b)^2)
    (hy : (scaledY F (a+b)+scaledY F a)*(scaledX F a-scaledX F b) =
      (scaledY F a-scaledY F b)*(scaledX F a-scaledX F (a+b)))
    (hne : hValue F a/a^2 ≠ hValue F b/b^2) :
    let x := hValue F a/a^2
    let y := -2*hValue (ySeries F) a/a^3
    let u := hValue F b/b^2
    let v := -2*hValue (ySeries F) b/b^3
    let z := hValue F (a+b)/(a+b)^2
    let d := -2*hValue (ySeries F) (a+b)/(a+b)^3
    let m := (y-v)/(x-u)
    z = m^2/4-x-u ∧ d = -y+m*(x-z) := by
  have ex (t : K) : hValue (scaledX F t) 1 = hValue F t/t^2 := by
    rw [hValue_scaledX, div_eq_mul_inv, mul_comm]
  have ey (t : K) : hValue (scaledY F t) 1 = -2*hValue (ySeries F) t/t^3 := by
    rw [hValue_scaledY, div_mul_eq_mul_div]
  have mx {t : K} (ht : F ∈ valueRing t) : scaledX F t ∈ valueRing (1 : K) :=
    (valueRing 1).mul_mem (C_mem_valueRing _ _) (rescale_mem_valueRing ht)
  have my {t : K} (ht : ySeries F ∈ valueRing t) : scaledY F t ∈ valueRing (1 : K) :=
    (valueRing 1).mul_mem (C_mem_valueRing _ _) (rescale_mem_valueRing ht)
  simpa only [ex, ey] using valueChordRing _ _ _ _ _ _
    (mx hFa) (my hYa) (mx hFb) (my hYb) (mx hFab) (my hYab) hx hy (by rwa [ex,ex])

#print axioms scaledValue
end Q484.HeightDisk
