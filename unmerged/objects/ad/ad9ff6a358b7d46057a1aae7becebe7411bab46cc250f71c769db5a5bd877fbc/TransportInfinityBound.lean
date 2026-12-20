import Q484.CrystalFull.TransportHomogeneous
import Q484.Crystal.TracePolynomialOrder
import Q484.Crystal.TraceTranscendental

namespace Q484.Crystal
open HahnSeries Polynomial
variable {k U : Type*} [Field k] [Field U] [Algebra k U]
set_option maxHeartbeats 1800000

theorem transport_order_split (u v : LaurentSeries k) (n : ℤ) (hn : n ≤ 0) (h : n ≤ (u+v).order)
    (hne : u.order ≠ v.order) : n ≤ u.order ∧ n ≤ v.order := by
  have aux (a b : LaurentSeries k) (e : n ≤ (a+b).order) (lt : a.order < b.order)
      (na : a ≠ 0) : n ≤ a.order := by
    by_contra! he
    have hz := coeff_eq_zero_of_lt_order (he.trans_le e)
    rw [HahnSeries.coeff_add,coeff_eq_zero_of_lt_order lt,add_zero,coeff_order_eq_zero] at hz
    exact na hz
  by_cases hu : u = 0
  · rw [hu,zero_add] at h
    rw [hu,order_zero]
    exact ⟨hn,h⟩
  by_cases hv : v = 0
  · rw [hv,add_zero] at h
    rw [hv,order_zero]
    exact ⟨h,hn⟩
  rcases lt_or_gt_of_ne hne with hl|hl
  · have e := aux u v h hl hu
    exact ⟨e,e.trans hl.le⟩
  · rw [add_comm] at h
    have e := aux v u h hl hv
    exact ⟨e.trans hl.le,e⟩

theorem transport_infinity_bound (W : WeierstrassCurve k)
    (f : U →ₐ[k] LaurentSeries k) (x y : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k U W.a₁*x*y + algebraMap k U W.a₃*y =
      x^3 + algebraMap k U W.a₂*x^2 + algebraMap k U W.a₄*x + algebraMap k U W.a₆)
    (z : U) (hz : z ∈ Algebra.adjoin k ({x,y} : Set U)) (n : ℕ)
    (ord : -3*(n:ℤ) ≤ (f z).order) :
    z/y^n ∈ Algebra.adjoin k ({x/y,y⁻¹} : Set U) := by
  let C := Algebra.adjoin k ({x/y,y⁻¹} : Set U)
  have hx : x/y ∈ C := Algebra.subset_adjoin (by simp)
  have hy : y⁻¹ ∈ C := Algebra.subset_adjoin (by simp)
  have ny : f y ≠ 0 := by intro e; rw [e,order_zero] at oy; omega
  have y0 : y ≠ 0 := fun h => ny (by rw [h,map_zero])
  have hc := transport_infinity_cubic x y y0 C hx hy W eq
  obtain ⟨P,Q,rfl⟩ := trace_affine_ring W x y eq z hz
  by_cases hq : Q = 0
  · rw [hq,map_zero,zero_mul,add_zero] at ord ⊢
    apply transport_infinity_polynomial x y y0 C hx hy hc P
    by_cases hp : P = 0
    · simp [hp]
    rw [trace_polynomial_order f x ox P hp] at ord
    omega
  have nq : f (aeval x Q) ≠ 0 := by
    intro e
    exact trace_transcendental f x ox ⟨Q,hq,f.injective (e.trans (map_zero f).symm)⟩
  have oq := order_mul nq ny
  rw [trace_polynomial_order f x ox Q hq,oy] at oq
  rw [map_add,map_mul] at ord
  have hpq : (f (aeval x P)).order ≠ (f (aeval x Q)*f y).order := by
    by_cases hp : P = 0
    · rw [hp,map_zero,map_zero,order_zero]; omega
    rw [trace_polynomial_order f x ox P hp]
    omega
  obtain ⟨op,oq'⟩ := transport_order_split _ _ _ (by omega) ord hpq
  rw [add_div]
  apply C.add_mem
  · apply transport_infinity_polynomial x y y0 C hx hy hc P
    by_cases hp : P = 0
    · simp [hp]
    rw [trace_polynomial_order f x ox P hp] at op
    omega
  · have hn : 0 < n := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ,mul_div_mul_right _ _ y0]
    exact transport_infinity_polynomial x y y0 C hx hy hc Q m (by omega)

end Q484.Crystal

