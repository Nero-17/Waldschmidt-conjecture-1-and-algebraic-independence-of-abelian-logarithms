import Q484.CrystalFull.TransportInfinityBound
import Q484.Crystal.TraceEvenOdd

namespace Q484.Crystal
open HahnSeries
variable {k U : Type*} [Field k] [Field U] [Algebra k U]
set_option maxHeartbeats 1600000

theorem transport_infinity_clear (W : WeierstrassCurve k)
    (f : U →ₐ[k] LaurentSeries k) (x y : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k U W.a₁*x*y + algebraMap k U W.a₃*y =
      x^3 + algebraMap k U W.a₂*x^2 + algebraMap k U W.a₄*x + algebraMap k U W.a₆)
    (e : U) (he : e ∈ Algebra.adjoin k ({x,y} : Set U)) (ne : e ≠ 0) :
    let R := Algebra.adjoin k ({x,y} : Set U)
    let S := Algebra.adjoin k ({x/y,y⁻¹} : Set U)
    ∃ n : ℕ, e^3/y^n ∈ S ∧ (f (e^3/y^n)).order = 0 ∧
      (f (e^3/y^n)).coeff 0 ≠ 0 ∧
      ∀ z : U, e*z ∈ R → 0 ≤ (f z).order → e^3/y^n*z ∈ S := by
  intro R S
  have hn : (f e).order ≤ 0 := by
    by_contra! h
    obtain ⟨P,Q,heq⟩ := trace_affine_ring W x y eq e he
    obtain ⟨c,hc⟩ := trace_even_odd f x y oy (trace_polynomial_order f x ox)
      P Q (by rw [← heq]; exact h.le)
    have a := coeff_eq_zero_of_lt_order h
    rw [heq,hc,f.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,
      coeff_single_same] at a
    exact ne (by rw [heq,hc,a,map_zero])
  let n := (-(f e).order).toNat
  have en : (n:ℤ) = -(f e).order := Int.toNat_of_nonneg (neg_nonneg.mpr hn)
  have ep : (f (e^3)).order = -3*(n:ℤ) := by
    rw [map_pow,order_pow,nsmul_eq_mul,en]; ring
  have ny : f y ≠ 0 := by intro h; rw [h,order_zero] at oy; omega
  have y0 : y ≠ 0 := fun h => ny (by rw [h,map_zero])
  have nd : f (e^3/y^n) ≠ 0 := fun h => div_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ y0)
    (f.injective (h.trans (map_zero f).symm))
  have od := order_mul nd (pow_ne_zero n ny)
  rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero n y0),ep,map_pow,
    order_pow,nsmul_eq_mul,oy] at od
  have oo : (f (e^3/y^n)).order = 0 := by linarith
  refine ⟨n,transport_infinity_bound W f x y ox oy eq _ (R.pow_mem he 3) n ep.ge,
    oo,?_,?_⟩
  · rw [← oo]
    exact coeff_order_eq_zero.not.mpr nd
  · intro z hz oz
    by_cases h : z = 0
    · rw [h,mul_zero]; exact S.zero_mem
    have nz : f z ≠ 0 := fun a => h (f.injective (a.trans (map_zero f).symm))
    have nz' : f (e^3) ≠ 0 := fun a => pow_ne_zero 3 ne (f.injective (a.trans (map_zero f).symm))
    rw [div_mul_eq_mul_div]
    apply transport_infinity_bound W f x y ox oy eq
    · rw [pow_succ,mul_assoc]
      exact R.mul_mem (R.pow_mem he _) hz
    · rw [map_mul,order_mul nz' nz,ep]; omega

end Q484.Crystal
