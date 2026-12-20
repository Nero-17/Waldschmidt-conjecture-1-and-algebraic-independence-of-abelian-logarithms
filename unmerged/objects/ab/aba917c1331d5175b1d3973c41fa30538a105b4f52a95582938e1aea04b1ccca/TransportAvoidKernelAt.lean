import Mathlib

namespace Q484.Crystal

variable {O M k : Type*} [CommRing O] [Field M] [Field k] [Algebra O M]
    {R : Subalgebra O M} {v : R →+* k} {x y : M} {a b : k}

def TransportAt {R : Subalgebra O M} (v : R →+* k) (x : M) (a : k) : Prop :=
  ∃ n d : R, v d ≠ 0 ∧ x*d.val = n.val ∧ a*v d = v n

namespace TransportAt

theorem of_mem (v : R →+* k) (r : R) : TransportAt v r.val (v r) :=
  ⟨r,1,by simp,by simp,by simp⟩

theorem add (h : TransportAt v x a) (g : TransportAt v y b) : TransportAt v (x+y) (a+b) := by
  obtain ⟨m,d,hd,hx,ha⟩ := h
  obtain ⟨n,e,he,hy,hb⟩ := g
  refine ⟨m*e+n*d,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · change (x+y)*(d.val*e.val) = m.val*e.val + n.val*d.val
    rw [← hx,← hy]; ring
  · rw [map_add,map_mul,map_mul,map_mul,← ha,← hb]; ring

theorem neg (h : TransportAt v x a) : TransportAt v (-x) (-a) := by
  obtain ⟨m,d,hd,hx,ha⟩ := h
  exact ⟨-m,d,hd,by rw [neg_mul,hx]; rfl,by rw [neg_mul,ha,map_neg]⟩

theorem sub (h : TransportAt v x a) (g : TransportAt v y b) : TransportAt v (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : TransportAt v x a) (g : TransportAt v y b) : TransportAt v (x*y) (a*b) := by
  obtain ⟨m,d,hd,hx,ha⟩ := h
  obtain ⟨n,e,he,hy,hb⟩ := g
  refine ⟨m*n,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · change x*y*(d.val*e.val) = m.val*n.val
    rw [mul_mul_mul_comm,hx,hy]
  · rw [map_mul,map_mul,mul_mul_mul_comm,ha,hb]

theorem pow (h : TransportAt v x a) (i : ℕ) : TransportAt v (x^i) (a^i) := by
  induction i with
  | zero => simpa using of_mem v 1
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem ne (h : TransportAt v x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨m,d,hd,hx,he⟩ := h
  intro e
  have hm : m = 0 := Subtype.ext (hx.symm.trans (by rw [e,zero_mul]; rfl))
  exact mul_ne_zero ha hd (he.trans (by rw [hm,map_zero]))

theorem inv (h : TransportAt v x a) (ha : a ≠ 0) : TransportAt v x⁻¹ a⁻¹ := by
  have hn := h.ne ha
  obtain ⟨m,d,hd,hx,he⟩ := h
  exact ⟨d,m,he ▸ mul_ne_zero ha hd,by rw [← hx,inv_mul_cancel_left₀ hn],
    by rw [← he,inv_mul_cancel_left₀ ha]⟩

theorem div (h : TransportAt v x a) (g : TransportAt v y b) (hb : b ≠ 0) :
    TransportAt v (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hb)

theorem pair (h : TransportAt v x a) (g : TransportAt v y b) :
    ∃ d : R, v d ≠ 0 ∧ d.val*x ∈ R ∧ d.val*y ∈ R := by
  obtain ⟨m,d,hd,hx,_⟩ := h
  obtain ⟨n,e,he,hy,_⟩ := g
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · change d.val*e.val*x ∈ R
    rw [mul_comm _ x,← mul_assoc,hx]
    exact (m*e).property
  · change d.val*e.val*y ∈ R
    rw [mul_assoc,mul_comm _ y,hy]
    exact (d*n).property
end TransportAt
#print axioms TransportAt.inv
#print axioms TransportAt.pair
end Q484.Crystal
