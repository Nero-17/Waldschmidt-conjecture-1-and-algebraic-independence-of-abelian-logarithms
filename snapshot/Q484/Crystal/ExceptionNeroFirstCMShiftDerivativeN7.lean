import Q484.Crystal.ExceptionNeroFirstCMIntegralFrameN7
namespace Q484.Crystal.NeroFirstCopy
theorem firstCMShiftDerivative {R A : Type*} [Field R] [CommRing A] [Algebra R A]
    (π u a₂ a₄ : R) (hp : π ≠ 0) (hu : u^3=1) (hr : π^2*u=1-u)
    (h₂ : π^2*a₂ = -3) (h₄ : π^4*a₄ = 3) (x : A) :
    algebraMap R A u * (3*(algebraMap R A u*(x+1))^2 +
      2*algebraMap R A a₂*(algebraMap R A u*(x+1)) + algebraMap R A a₄) =
      3*x^2 + 2*algebraMap R A a₂*x + algebraMap R A a₄ := by
  let f := algebraMap R A
  have step (y : A) : f π ^ 4 * (3*y^2 + 2*f a₂*y + f a₄) =
      3*(f π ^ 2*y-1)^2 := by
    have h := congrArg f h₂
    have g := congrArg f h₄
    simp only [map_mul,map_pow,map_neg,map_ofNat] at h g
    linear_combination 2*(f π)^2*y*h + g
  have tr : f π ^ 2 * (f u * (x+1)) - 1 = f u * (f π ^ 2 * x-1) := by
    have h := congrArg f hr
    simp only [map_mul,map_pow,map_sub,map_one] at h
    linear_combination h
  apply (IsUnit.mul_right_inj ((isUnit_iff_ne_zero.mpr hp).map f |>.pow 4)).mp
  rw [mul_left_comm,step,step,tr]
  have h : f u ^ 3 = 1 := by rw [← map_pow,hu,map_one]
  linear_combination 3 * (f π ^ 2 * x - 1)^2 * h
#print axioms firstCMShiftDerivative
end Q484.Crystal.NeroFirstCopy