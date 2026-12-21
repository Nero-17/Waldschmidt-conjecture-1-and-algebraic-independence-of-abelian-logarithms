import Q484.Crystal.ExceptionNeroFirstCMShiftAffineN7
import Q484.Crystal.ExceptionNeroFirstCMShiftPullN7
namespace Q484.Crystal.NeroFirstCopy
theorem firstCMShiftJoint {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (ζ : R) (hz : ζ^2+ζ+1=0)
    (i : (firstCMCurve ζ).CoordinateRing →ₐ[R] A)
    (t z : A) (h : pdInfinityEq (firstCMCurve ζ) t z = 0)
    (hx : t = i (traceFrobX (firstCMCurve ζ))*z)
    (hy : i (traceFrobY (firstCMCurve ζ))*z = 1) :
    let W := firstCMCurve ζ
    ∃ (f : W.CoordinateRing →ₐ[R] W.CoordinateRing) (g : pdInfinityRing W →ₐ[R] A),
      f (traceFrobX W) = algebraMap R W.CoordinateRing (ζ^2) * (traceFrobX W + 1) ∧
      f (traceFrobY W) = traceFrobY W ∧
      g (traceFrobT W) = i (f (traceFrobX W)) * g (traceFrobZ W) ∧
      i (f (traceFrobY W)) * g (traceFrobZ W) = 1 ∧
      g (traceFrobZ W) = z := by
  let W := firstCMCurve ζ
  have hu : (ζ^2)^2+ζ^2+1=0 := by linear_combination (ζ^2-ζ+1)*hz
  obtain ⟨f,hf,hfy⟩ := firstCMShiftAffine W (ζ^2) hu rfl rfl rfl
  obtain ⟨g,hg,hgz⟩ := firstCMShiftInfinity ζ hz t z h
  refine ⟨f,g,hf,hfy,?_,?_,hgz⟩
  · change g (traceFrobT (firstCMCurve ζ)) = i (f (traceFrobX W)) * g (traceFrobZ (firstCMCurve ζ))
    rw [hg,hgz,hf,map_mul,i.commutes,map_add,map_one,hx]
    unfold W
    ring
  · rw [hfy]
    exact (congrArg (i (traceFrobY W) * ·) hgz).trans hy
#print axioms firstCMShiftJoint
end Q484.Crystal.NeroFirstCopy