import Q484.HeightFull.MarkedUnitRawPeriod
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {G : Type} [AddCommGroup G]

theorem localRatioChart (i : Additive ℂˣ →+ G) (inj : Function.Injective i)
    (b r b' r' a : G) (l m c y : ℂˣ)
    (hl : b = r + i (Additive.ofMul l)) (hm : b' = r' + i (Additive.ofMul m))
    (hc : r + a - r' = i (Additive.ofMul c))
    (hy : b + a - b' = i (Additive.ofMul y)) :
    (y : ℂ) * m = c * l := by
  have h : Additive.ofMul y + Additive.ofMul m = Additive.ofMul c + Additive.ofMul l := by
    apply inj
    rw [map_add,map_add,← hy,← hc,hl,hm]
    abel
  exact congrArg (fun t : Additive ℂˣ => (t.toMul : ℂ)) h

theorem localRatioCross {S : ℂ → ℂ} (v q z : ℂ) (n d U W : ℂ)
    (l m c y : ℂˣ)
    (hv : S v ≠ 0) (hq : S q ≠ 0) (hw : W ≠ 0)
    (h : (y : ℂ) * m = c * l)
    (hl : (l : ℂ) * S (z+q) = U * S z)
    (hm : (m : ℂ) * S (z+v+q) = W * S (z+v))
    (hy : n = d * y) :
    n * sigmaRawDen S z v q =
      ((c : ℂ) * U * S (v+q) / (W * S v * S q)) * (d * sigmaRawNum S z v q) := by
  unfold sigmaRawNum sigmaRawDen
  rw [hy,div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (mul_ne_zero hw hv) hq)]
  calc
    _ = d * (y : ℂ) * (W * S (z+v)) * S (z+q) * S (v+q) * S v * S q := by ring
    _ = d * ((y : ℂ) * m) * S (z+q) * S (z+v+q) * S (v+q) * S v * S q := by rw [← hm]; ring
    _ = d * c * ((l : ℂ) * S (z+q)) * S (z+v+q) * S (v+q) * S v * S q := by rw [h]; ring
    _ = _ := by rw [hl]; ring

#print axioms localRatioCross
#print axioms localRatioChart
end Q484.Height.MarkedUnit
