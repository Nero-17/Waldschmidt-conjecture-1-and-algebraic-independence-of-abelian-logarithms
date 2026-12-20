import Q484.Crystal.TraceAffineRing

namespace Q484.Crystal
open Polynomial
variable {k U : Type*} [Field k] [Field U] [Algebra k U] (x y : U) (hy : y ≠ 0)
  (C : Subalgebra k U) (hx : x/y ∈ C) (hz : y⁻¹ ∈ C)
include hy hx hz
set_option maxHeartbeats 1500000

theorem transport_infinity_cubic (W : WeierstrassCurve k)
    (eq : y^2 + algebraMap k U W.a₁*x*y + algebraMap k U W.a₃*y =
      x^3 + algebraMap k U W.a₂*x^2 + algebraMap k U W.a₄*x + algebraMap k U W.a₆) :
    x^3 / y^2 ∈ C := by
  have e : x^3 / y^2 = 1 + algebraMap k U W.a₁*(x/y) + algebraMap k U W.a₃*y⁻¹ -
      algebraMap k U W.a₂*(x/y)^2 - algebraMap k U W.a₄*(x/y)*y⁻¹ -
      algebraMap k U W.a₆*(y⁻¹)^2 := by
    field_simp
    linear_combination -eq
  rw [e]
  exact C.sub_mem (C.sub_mem (C.sub_mem (C.add_mem
    (C.add_mem C.one_mem (C.mul_mem (C.algebraMap_mem _) hx))
    (C.mul_mem (C.algebraMap_mem _) hz)) (C.mul_mem (C.algebraMap_mem _) (C.pow_mem hx 2)))
    (C.mul_mem (C.mul_mem (C.algebraMap_mem _) hx) hz))
    (C.mul_mem (C.algebraMap_mem _) (C.pow_mem hz 2))

theorem transport_infinity_monomial (hc : x^3/y^2 ∈ C) (i n : ℕ)
    (hi : 2*i ≤ 3*n) : x^i / y^n ∈ C := by
  have b : i%3 + 2*(i/3) ≤ n := by omega
  have e : x^i / y^n = (x/y)^(i%3) * (x^3/y^2)^(i/3) * (y⁻¹)^(n-(i%3+2*(i/3))) := by
    rw [div_pow,div_pow,← pow_mul,← pow_mul,div_mul_div_comm,← pow_add,← pow_add,
      Nat.mod_add_div,inv_pow,← div_eq_mul_inv,div_div,← pow_add,Nat.add_sub_of_le b]
  rw [e]
  exact C.mul_mem (C.mul_mem (C.pow_mem hx _) (C.pow_mem hc _)) (C.pow_mem hz _)

theorem transport_infinity_polynomial (hc : x^3/y^2 ∈ C) (P : k[X]) (n : ℕ)
    (hp : 2*P.natDegree ≤ 3*n) : aeval x P / y^n ∈ C := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum,Finset.sum_div]
  apply C.sum_mem
  intro i hi
  rw [map_mul,aeval_C,map_pow,aeval_X,mul_div_assoc]
  exact C.mul_mem (C.algebraMap_mem _) (transport_infinity_monomial x y hy C hx hz hc i n
    (by rw [Finset.mem_range] at hi; omega))

end Q484.Crystal


