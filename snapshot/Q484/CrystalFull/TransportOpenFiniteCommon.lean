import Mathlib
namespace Q484.Crystal
set_option maxHeartbeats 1200000

variable {O M A : Type*} [CommRing O] [Field M] [Algebra O M] [CommRing A]
  (R : Subalgebra O M) (t : R) (x y : M)
  (f : R →+* A) (sur : Function.Surjective f)

include sur in
theorem transport_open_match_one (hy : y ≠ 0)
    (d e : R) (h : d + t * e = 1)
    (hdx : d.val * x ∈ R) (hdy : d.val * y ∈ R)
    (heu : e.val * (x/y) ∈ R) (hew : e.val * y⁻¹ ∈ R)
    (D E B : A) (H : D + f t * E = 1)
    (cross : f ⟨_,hew⟩ * B = f e * D) :
    ∃ d' e' : R, d' + t * e' = 1 ∧
      d'.val * x ∈ R ∧ d'.val * y ∈ R ∧
      e'.val * (x/y) ∈ R ∧ e'.val * y⁻¹ ∈ R ∧
      f e' = (f t)^3 * (f e)^2 * E^2 := by
  let a : R := ⟨_,hew⟩
  obtain ⟨l,hl⟩ := sur (B * (2 - D))
  let r := d + (t*l)*a
  let d' := d + (t*e)*r
  let e' := (1-r)*e
  have ax : a.val * x ∈ R := by
    change e.val * y⁻¹ * x ∈ R
    rw [mul_assoc,mul_comm (y⁻¹),← div_eq_mul_inv]
    exact heu
  have ay : a.val * y ∈ R := by
    change e.val * y⁻¹ * y ∈ R
    rw [mul_assoc,inv_mul_cancel₀ hy,mul_one]
    exact e.property
  have clear (z : M) (hz : d.val * z ∈ R) (ha : a.val * z ∈ R) : d'.val * z ∈ R := by
    have hr : r.val * z ∈ R := by
      rw [show r.val = d.val + (t*l).val*a.val from rfl,add_mul,mul_assoc]
      exact R.add_mem hz (R.mul_mem (t*l).property ha)
    rw [show d'.val = d.val + (t*e).val*r.val from rfl,add_mul,mul_assoc]
    exact R.add_mem hz (R.mul_mem (t*e).property hr)
  have transfer (z : M) (hz : e.val * z ∈ R) : e'.val * z ∈ R := by
    rw [show e'.val = (1-r).val * e.val from rfl,mul_assoc]
    exact R.mul_mem (1-r).property hz
  refine ⟨d',e',?_,clear x hdx ax,clear y hdy ay,transfer _ heu,transfer _ hew,?_⟩
  · unfold d' e'
    linear_combination h
  have he : f d + f t * f e = 1 := by simpa using congrArg f h
  have hr : f r = f d + f t * (f e * D) * (2-D) := by
    unfold r
    rw [map_add,map_mul,map_mul,hl,← cross]
    change f d + f t * (B * (2 - D)) * f a = f d + f t * (f a * B) * (2-D)
    ring
  unfold e'
  rw [map_mul,map_sub,map_one,hr,show f d = 1 - f t * f e from eq_sub_of_add_eq he,
    show D = 1 - f t * E from eq_sub_of_add_eq H]
  ring

variable {O' M' : Type*} [CommRing O'] [Field M'] [Algebra O' M']
  (R' : Subalgebra O' M') (t' : R') (x' y' : M')
  (g : R' →+* A) (sur' : Function.Surjective g)

include sur sur' in
theorem transport_open_match (hy : y ≠ 0) (hy' : y' ≠ 0)
    (ht : f t = g t')
    (d e : R) (h : d + t * e = 1)
    (hdx : d.val * x ∈ R) (hdy : d.val * y ∈ R)
    (heu : e.val * (x/y) ∈ R) (hew : e.val * y⁻¹ ∈ R)
    (D E : R') (H : D + t' * E = 1)
    (hDx : D.val * x' ∈ R') (hDy : D.val * y' ∈ R')
    (hEu : E.val * (x'/y') ∈ R') (hEw : E.val * y'⁻¹ ∈ R')
    (cross : f ⟨_,hew⟩ * g ⟨_,hDy⟩ = f e * g D)
    (cross' : g ⟨_,hEw⟩ * f ⟨_,hdy⟩ = g E * f d) :
    ∃ (d' e' : R) (D' E' : R'), d' + t * e' = 1 ∧
      d'.val * x ∈ R ∧ d'.val * y ∈ R ∧
      e'.val * (x/y) ∈ R ∧ e'.val * y⁻¹ ∈ R ∧
      D' + t' * E' = 1 ∧ D'.val * x' ∈ R' ∧ D'.val * y' ∈ R' ∧
      E'.val * (x'/y') ∈ R' ∧ E'.val * y'⁻¹ ∈ R' ∧
      f d' = g D' ∧ f e' = g E' := by
  obtain ⟨d',e',h₁,h₂,h₃,h₄,h₅,he⟩ := transport_open_match_one R t x y f sur hy
    d e h hdx hdy heu hew (g D) (g E) _ (by rw [ht]; simpa using congrArg g H) cross
  obtain ⟨D',E',H₁,H₂,H₃,H₄,H₅,hE⟩ := transport_open_match_one R' t' x' y' g sur' hy'
    D E H hDx hDy hEu hEw (f d) (f e) _ (by rw [← ht]; simpa using congrArg f h) cross'
  have heq : f e' = g E' := by rw [he,hE,ht]; ring
  refine ⟨d',e',D',E',h₁,h₂,h₃,h₄,h₅,H₁,H₂,H₃,H₄,H₅,?_,heq⟩
  rw [eq_sub_of_add_eq h₁,eq_sub_of_add_eq H₁,map_sub,map_sub,map_mul,map_mul,
    map_one,map_one,ht,heq]

#print axioms transport_open_match
end Q484.Crystal
