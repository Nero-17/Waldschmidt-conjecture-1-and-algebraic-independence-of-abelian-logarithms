import Q484.Katz.Entry77Shift
import Q484.Crystal.Legendre

namespace Q484.Katz
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1200000
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

theorem entry77_pair (D : R →+ R)
    (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)
    (center endpoint : R →+* K)
    (constant : ∀ a, D a = 0 → endpoint a = center a)
    (t u v y : R) (e : K)
    (hu : D (D u) = -(t * (t - 1)) * u)
    (hv : D (D v) = -(t * (t - 1)) * v)
    (hy : D (D y) = -(t * (t - 1)) * y)
    (u0 : center u = 1) (v0 : center v = 0)
    (du0 : center (D u) = 0) (dv0 : center (D v) = 1)
    (hy0 : center (D y) = e) :
    endpoint y = endpoint u * center y + endpoint v * e ∧
    endpoint (D y) = endpoint (D u) * center y + endpoint (D v) * e := by
  have a := constant _ (legendre_wronskian_deriv D prodRule y v t hy hv)
  have b := constant _ (legendre_wronskian_deriv D prodRule u y t hu hy)
  have det := legendre_wronskian D prodRule center endpoint constant u v t hu hv u0 v0 dv0
  simp only [map_sub,map_mul,v0,dv0,u0,du0,hy0,zero_mul,mul_zero,one_mul,mul_one,sub_zero] at a b
  constructor
  · linear_combination endpoint u * a + endpoint v * b - endpoint y * det
  · linear_combination endpoint (D u) * a + endpoint (D v) * b - endpoint (D y) * det

#print axioms entry77_pair
end Q484.Katz
