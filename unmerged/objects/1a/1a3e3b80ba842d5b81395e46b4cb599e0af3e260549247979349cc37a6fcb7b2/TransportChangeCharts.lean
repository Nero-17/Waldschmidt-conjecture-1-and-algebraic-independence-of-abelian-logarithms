import Q484.Crystal.TraceTransportFrobBasis
import Q484.Crystal.PDInfinityCover

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (E : WeierstrassCurve R) (v : VariableChange R)
local notation "ι" => algebraMap R S
set_option maxHeartbeats 2600000

noncomputable def transportDen (x z : S) : S :=
  (ι (↑v.u⁻¹ : R))^3 * (1 - ι v.s*(x-ι v.r*z)-ι v.t*z)

theorem transport_change_cover (x z : S) (h : pdInfinityEq E.toAffine x z = 0) :
    IsCoprime z (transportDen v x z) := by
  have hx : x^3 = z*(1 + ι E.a₁*x + ι E.a₃*z - ι E.a₂*x^2 - ι E.a₄*x*z - ι E.a₆*z^2) := by
    unfold pdInfinityEq at h
    dsimp only [toAffine] at h
    linear_combination -h
  let I := Ideal.span ({z} : Set S)
  let q := Ideal.Quotient.mk I
  have hz : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hn : (q x)^3 = 0 := by rw [← map_pow,hx,map_mul,hz,zero_mul]
  let t := (ι (↑v.u : R))^3 * (1 + ι v.s*x + (ι v.s*x)^2)
  have hu : q (ι (↑v.u : R)) * q (ι (↑v.u⁻¹ : R)) = 1 := by
    rw [← map_mul,← map_mul,Units.mul_inv,map_one,map_one]
  have ht : q (1-t*transportDen v x z) = 0 := by
    simp only [t,transportDen,map_sub,map_one,map_add,map_pow,map_mul,hz,mul_zero,sub_zero]
    rw [mul_mul_mul_comm (q (ι (↑v.u : R)) ^ 3),← mul_pow,hu,one_pow,one_mul]
    linear_combination (q (ι v.s))^3 * hn
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp
    (show 1-t*transportDen v x z ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp ht)
  exact ⟨r,t,by rw [mul_comm r,← hr,sub_add_cancel]⟩

theorem transport_change_affine (x y : S) (h : (E.toAffine.map ι).Equation x y) :
    ∃ f : (v • E).toAffine.CoordinateRing →ₐ[R] S,
      f (traceFrobX (v • E).toAffine) = (ι (↑v.u⁻¹ : R))^2*(x-ι v.r) ∧
      f (traceFrobY (v • E).toAffine) = (ι (↑v.u⁻¹ : R))^3*(y-ι v.s*(x-ι v.r)-ι v.t) := by
  let W := (v • E).toAffine
  let a := (ι (↑v.u⁻¹ : R))^2*(x-ι v.r)
  let b := (ι (↑v.u⁻¹ : R))^3*(y-ι v.s*(x-ι v.r)-ι v.t)
  have he : W.polynomial.eval₂ (aeval a : R[X] →ₐ[R] S).toRingHom b = 0 := by
    simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
    change b^2 + aeval a (C W.a₁ * X + C W.a₃)*b -
      aeval a (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆) = 0
    rw [Affine.equation_iff'] at h
    simp only [W,a,b,toAffine,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      variableChange_def,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X,aeval_C] at h ⊢
    linear_combination (ι (↑v.u⁻¹ : R))^6 * h
  exact ⟨AdjoinRoot.liftAlgHom W.polynomial (aeval a) b he,
    (AdjoinRoot.liftAlgHom_of W.polynomial (aeval a) b he X).trans (aeval_X _),
    AdjoinRoot.liftAlgHom_root W.polynomial (aeval a) b he⟩

theorem transport_change_infinity (x z u : S)
    (h : pdInfinityEq E.toAffine x z = 0) (hu : transportDen v x z*u = 1) :
    ∃ f : pdInfinityRing (v • E).toAffine →ₐ[R] S,
      f (traceFrobT (v • E).toAffine) = (ι (↑v.u⁻¹ : R))^2*(x-ι v.r*z)*u ∧
      f (traceFrobZ (v • E).toAffine) = z*u := by
  let W := (v • E).toAffine
  let a := (ι (↑v.u⁻¹ : R))^2*(x-ι v.r*z)*u
  let b := z*u
  let d := transportDen v x z*u
  have eq : b*d^2 + ι W.a₁*a*b*d + ι W.a₃*b^2*d - a^3 -
      ι W.a₂*a^2*b - ι W.a₄*a*b^2 - ι W.a₆*b^3 = 0 := by
    simp only [W,a,b,d,transportDen,pdInfinityEq,toAffine,variableChange_def,
      map_add,map_sub,map_mul,map_pow,map_ofNat] at h ⊢
    linear_combination u^3*(ι (↑v.u⁻¹ : R))^6 * h
  rw [show d = 1 from hu,one_pow,mul_one,mul_one,mul_one] at eq
  have he := (pdInfinity_eval W a b).trans eq
  exact ⟨AdjoinRoot.liftAlgHom (pdInfinityPolynomial W) (aeval a) b he,
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial W) (aeval a) b he X).trans (aeval_X _),
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial W) (aeval a) b he⟩

end Q484.Crystal
