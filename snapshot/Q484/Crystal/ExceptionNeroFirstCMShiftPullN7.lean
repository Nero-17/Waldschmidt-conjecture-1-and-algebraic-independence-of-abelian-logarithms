import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
import Q484.Crystal.ExceptionNeroFirstInfinity
namespace Q484.Crystal.NeroFirstCopy
open Polynomial
theorem firstCMHomogeneous {A : Type*} [CommRing A] (u x z : A) (hu : u^2+u+1=0) :
    (u*(x+z))^3 + (1-u)*(u*(x+z))^2*z - u*(u*(x+z))*z^2 =
      x^3 + (1-u)*x^2*z - u*x*z^2 := by
  linear_combination ((u-1)*x^3+(2*u-1)*x^2*z+u*x*z^2)*hu

theorem firstCMShiftInfinity {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (ζ : R) (hz : ζ^2+ζ+1=0) (t z : A) (h : pdInfinityEq (firstCMCurve ζ) t z = 0) :
    ∃ g : pdInfinityRing (firstCMCurve ζ) →ₐ[R] A,
      g (traceFrobT (firstCMCurve ζ)) = algebraMap R A (ζ^2) * (t+z) ∧
      g (traceFrobZ (firstCMCurve ζ)) = z := by
  let V := firstCMCurve ζ
  let u := algebraMap R A (ζ^2)
  have hu : u^2+u+1=0 := by
    have hr : (ζ^2)^2+ζ^2+1=0 := by linear_combination (ζ^2-ζ+1)*hz
    unfold u
    rw [← map_pow,← map_add,← map_one (algebraMap R A),← map_add,hr,map_zero]
  have he : (pdInfinityPolynomial V).eval₂
      (aeval (u * (t+z)) : R[X] →ₐ[R] A).toRingHom z = 0 := by
    rw [pdInfinity_eval]
    simp only [V,pdInfinityEq,firstCMCurve,map_zero,map_sub,map_one,map_neg] at h ⊢
    change _ = 0
    unfold u
    linear_combination h - firstCMHomogeneous (algebraMap R A (ζ^2)) t z hu
  exact ⟨AdjoinRoot.liftAlgHom (pdInfinityPolynomial V) (aeval (u*(t+z))) z he,
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial V)
      (aeval (u*(t+z))) z he X).trans (aeval_X _),
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial V) (aeval (u*(t+z))) z he⟩
#print axioms firstCMShiftInfinity
end Q484.Crystal.NeroFirstCopy