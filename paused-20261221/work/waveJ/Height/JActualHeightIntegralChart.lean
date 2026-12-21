import Mathlib
namespace Q484.Crystal
open MvPolynomial
variable {R L : Type*} [CommRing R] [Field L]

theorem actualIntegralChartReduction (ι : R →+* L) (inj : Function.Injective ι)
    (I : Ideal R) (m : ℕ) (x : Bool → R)
    (U V : Bool → MvPolynomial Bool R)
    (h : ι (eval x (U false)) * ι (eval x (V true)) =
      ι (eval x (V false)) * ι (eval x (U true))) :
    let f := Ideal.Quotient.mk (I ^ m)
    ∀ (hb : IsUnit (f (eval x (U true)))) (hd : IsUnit (f (eval x (V true)))),
      f (eval x (U false)) * ↑(hb.unit⁻¹) =
      f (eval x (V false)) * ↑(hd.unit⁻¹) := by
  intro f hb hd
  have desc : eval x (U false) * eval x (V true) =
      eval x (V false) * eval x (U true) := by
    apply inj
    rw [map_mul, map_mul, h]
  have red := congrArg f desc
  rw [map_mul, map_mul] at red
  have hbi : f (eval x (U true)) * ↑(hb.unit⁻¹) = 1 := hb.unit.val_inv
  have hdi : f (eval x (V true)) * ↑(hd.unit⁻¹) = 1 := hd.unit.val_inv
  calc
    _ = (f (eval x (U false)) * f (eval x (V true))) *
        (↑(hb.unit⁻¹) * ↑(hd.unit⁻¹)) := by
          rw [mul_mul_mul_comm, hdi, mul_one]
    _ = _ := by
      rw [red, mul_comm (↑(hb.unit⁻¹) : R ⧸ I^m), mul_mul_mul_comm, hbi, mul_one]
end Q484.Crystal
