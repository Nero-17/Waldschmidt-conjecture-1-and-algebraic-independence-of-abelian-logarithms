import Q484.Crystal.ExceptionNeroFirstCMShiftPullN7
import Q484.Crystal.TraceTransportAffineRows

namespace Q484.Crystal.NeroFirstCopy
open Polynomial
set_option maxHeartbeats 3200000

theorem firstCMShiftAffine {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
    (u : R) (hu : u^2+u+1=0) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 1-u)
    (h₄ : W.a₄ = -u) :
    ∃ f : W.CoordinateRing →ₐ[R] W.CoordinateRing,
      f (traceFrobX W) = algebraMap R W.CoordinateRing u * (traceFrobX W + 1) ∧
      f (traceFrobY W) = traceFrobY W := by
  let x := traceFrobX W
  let y := traceFrobY W
  let v := algebraMap R W.CoordinateRing u
  have hv : v^2+v+1=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg (algebraMap R W.CoordinateRing) hu
  have eq (t : W.CoordinateRing) :
      W.polynomial.eval₂ (aeval t : R[X] →ₐ[R] W.CoordinateRing).toRingHom y =
        y^2 + algebraMap R W.CoordinateRing W.a₃*y -
          (t^3 + (1-v)*t^2 - v*t + algebraMap R W.CoordinateRing W.a₆) := by
    simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
      eval₂_pow,eval₂_X,eval₂_C]
    change y^2 + aeval t (C W.a₁ * X + C W.a₃) * y -
      aeval t (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆) = _
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,h₁,h₂,h₄,map_zero,map_sub,
      map_one,map_neg,zero_mul,zero_add,neg_mul,sub_eq_add_neg,v]
  have base : W.polynomial.eval₂ (aeval x : R[X] →ₐ[R] W.CoordinateRing).toRingHom y = 0 := by
    have e : AdjoinRoot.ofAlgHom R W.polynomial = aeval x :=
      Polynomial.algHom_ext (aeval_X _).symm
    rw [← e]
    exact AdjoinRoot.eval₂_root W.polynomial
  have shift := firstCMHomogeneous v x 1 hv
  simp only [one_pow,mul_one] at shift
  have he : W.polynomial.eval₂
      (aeval (v*(x+1)) : R[X] →ₐ[R] W.CoordinateRing).toRingHom y = 0 := by
    rw [eq,shift,← eq]
    exact base
  exact ⟨AdjoinRoot.liftAlgHom W.polynomial (aeval (v*(x+1))) y he,
    (AdjoinRoot.liftAlgHom_of W.polynomial (aeval (v*(x+1))) y he X).trans (aeval_X _),
    AdjoinRoot.liftAlgHom_root W.polynomial (aeval (v*(x+1))) y he⟩

#print axioms firstCMShiftAffine
end Q484.Crystal.NeroFirstCopy
