import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
open Polynomial
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem neroFirstInfinity (V : WeierstrassCurve.Affine R)
    (h₁ : V.a₁ = 0) (h₂ : V.a₂ = 0) (h₄ : V.a₄ = 0)
    (u : R) (hu : u^3 = 1) (t z : A) (h : pdInfinityEq V t z = 0) :
    ∃ g : pdInfinityRing V →ₐ[R] A,
      g (AdjoinRoot.of (pdInfinityPolynomial V) X) = algebraMap R A u * t ∧
      g (AdjoinRoot.root (pdInfinityPolynomial V)) = z := by
  have he : (pdInfinityPolynomial V).eval₂
      (aeval (algebraMap R A u * t) : R[X] →ₐ[R] A).toRingHom z = 0 := by
    rw [pdInfinity_eval]
    have ha : (algebraMap R A u)^3 = 1 := by rw [← map_pow, hu, map_one]
    simpa only [pdInfinityEq, h₁, h₂, h₄, map_zero, zero_mul, mul_pow, ha, one_mul] using h
  exact ⟨AdjoinRoot.liftAlgHom (pdInfinityPolynomial V) (aeval (algebraMap R A u * t)) z he,
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial V)
      (aeval (algebraMap R A u * t)) z he X).trans (aeval_X _),
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial V) (aeval (algebraMap R A u * t)) z he⟩

theorem neroFirstInfinityOverlap (u x y t z : A) (hx : x = t*y) (hz : z*y = 1) :
    u*x = (u*t)*y ∧ z*y = 1 ∧ u*t = (u*x)*z := by
  refine ⟨by rw [hx, mul_assoc], hz, ?_⟩
  rw [hx, ← mul_assoc u t y, mul_assoc (u*t) y z, mul_comm y z, hz, mul_one]

theorem neroFirstXiOverlap (u x z : A) :
    -((u*x)^2*z) = u^2 * (-(x^2*z)) := by ring

theorem neroFirstXiAffine {M : Type*} [AddCommGroup M] [Module A M]
    (u x : A) (w : M) :
    (-(u*x)) • (u • w) = u^2 • ((-x) • w) := by
  rw [smul_smul, smul_smul, show -(u*x)*u = u^2*(-x) by ring]

#print axioms neroFirstXiAffine
#print axioms neroFirstXiOverlap
#print axioms neroFirstInfinity
#print axioms neroFirstInfinityOverlap
end Q484.Crystal
