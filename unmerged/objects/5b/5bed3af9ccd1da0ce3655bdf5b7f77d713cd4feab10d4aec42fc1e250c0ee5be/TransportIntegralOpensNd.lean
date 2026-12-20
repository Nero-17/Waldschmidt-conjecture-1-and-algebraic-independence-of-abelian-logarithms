import Q484.CrystalFull.TransportInfinityClear
namespace Q484.Crystal
open HahnSeries
set_option maxHeartbeats 1400000
theorem transport_integral_opens_nd {k K : Type*} [Field k] [Field K] [Algebra k K]
    (W : WeierstrassCurve k) (f : K →ₐ[k] LaurentSeries k) (x y : K)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k K W.a₁*x*y + algebraMap k K W.a₃*y =
      x^3 + algebraMap k K W.a₂*x^2 + algebraMap k K W.a₄*x + algebraMap k K W.a₆)
    {A : Type*} [CommRing A] (φ : A →+* Algebra.adjoin k ({x,y} : Set K))
    (Y d e : A) (hy : (φ Y).val = y) (hd : d+Y*e=1) : φ d ≠ 0 := by
  intro hz
  have g := congrArg φ hd
  rw [map_add,map_mul,hz,zero_add,map_one] at g
  have ge : y*(φ e).val=1 := (congrArg (fun t : K => t*(φ e).val) hy.symm).trans (congrArg Subtype.val g)
  have hg := congrArg f ge
  rw [map_mul,map_one] at hg
  have nz : f y ≠ 0 := fun a => by rw [a,zero_mul] at hg; exact zero_ne_one hg
  have ne : f (φ e).val ≠ 0 := fun a => by rw [a,mul_zero] at hg; exact zero_ne_one hg
  have o := order_mul nz ne
  rw [hg,order_one,oy] at o
  have h : 0 < (f (φ e).val).order := by omega
  obtain ⟨P,Q,heq⟩ := trace_affine_ring W x y eq _ (φ e).property
  obtain ⟨c,hc⟩ := trace_even_odd f x y oy (trace_polynomial_order f x ox)
    P Q (by rw [← heq]; exact h.le)
  have a := coeff_eq_zero_of_lt_order h
  rw [heq,hc,f.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,
      coeff_single_same] at a
  exact ne (by rw [heq,hc,a,map_zero,map_zero])
#print axioms transport_integral_opens_nd
end Q484.Crystal
