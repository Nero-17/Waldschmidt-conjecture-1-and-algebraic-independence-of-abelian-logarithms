import Q484.CrystalFull.TransportIntegralOpens
namespace Q484.Crystal
set_option maxHeartbeats 1200000
theorem transport_integral_opens_match {O M k K : Type*} [CommRing O] [Field M] [Algebra O M]
    [Field k] [Field K] [Algebra k K]
    (R S : Subalgebra O M) (A B : Subalgebra k K)
    (Y : R) (z : S) (hy : Y.val ≠ 0) (hz : z.val = Y.val⁻¹)
    (t : K) (ht : t ≠ 0) (f : R →+* A) (g : S →+* B) (gz : (g z).val = t⁻¹)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a:M) = Y.val^n*(b:M) →
      (f a : K) = t^n*(g b : K))
    (v : S) (e₀ e : R) (b : S) (n : ℕ)
    (he : e.val = Y.val^n*(1+v.val*Y.val⁻¹)+e₀.val)
    (hb : b.val = e.val^3 * z.val^(n*3)) :
    (f e).val = t^n*(1+(g v).val*t⁻¹)+(f e₀).val ∧
    (g b).val = (f e).val^3*(t⁻¹)^(n*3) := by
  have h := compat n (e-e₀) (1+v*z) (by
    change e.val - e₀.val = Y.val^n*(1+v.val*z.val)
    rw [he,hz,add_sub_cancel_right])
  rw [map_sub,map_add,map_one,map_mul,Subalgebra.coe_sub,Subalgebra.coe_add,
    Subalgebra.coe_one,Subalgebra.coe_mul,gz] at h
  refine ⟨sub_eq_iff_eq_add.mp h,?_⟩
  have h' := compat (n*3) (e^3) b (by
    rw [Subalgebra.coe_pow,hb,hz,mul_left_comm,← mul_pow,mul_inv_cancel₀ hy,one_pow,mul_one])
  rw [map_pow,Subalgebra.coe_pow] at h'
  rw [h',mul_comm (t^_),mul_assoc,← mul_pow,mul_inv_cancel₀ ht,one_pow,mul_one]
#print axioms transport_integral_opens_match
end Q484.Crystal
