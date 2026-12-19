import Q484.Crystal.ExceptionNeroFirstManyEquality
import Q484.Crystal.ExceptionNeroFirstCrystalRing
import Q484.Crystal.ExceptionGeometricBounds

namespace Q484.Crystal.NeroFirstCopy
open Module TensorProduct MulOpposite Q484.CrystalFull Q484.JointCrystal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2300000

theorem firstRowArrow {K H E T : Type} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup E] [Module K E]
    [AddCommGroup T] [Module K T]
    (b : Basis (Fin 2) K H) (d : Basis (Fin 2) K E) (f : Basis (Fin 2) K T)
    (x : H ≃ₗ[K] E) (y : H ≃ₗ[K] T) (q : T →ₗ[K] E) (g : Module.End K H)
    (nat : ∀ z, q (y z) = x (g z)) :
    (LinearMap.toMatrix b f y.toLinearMap).transpose *
      (LinearMap.toMatrix f d q).transpose =
      (LinearMap.toMatrix b b g).transpose * (LinearMap.toMatrix b d x.toLinearMap).transpose := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  exact congrArg (fun v : H →ₗ[K] E => (LinearMap.toMatrix b d v).transpose) (LinearMap.ext nat)

theorem firstRowAtLift {K H E D : Type} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [AddCommGroup E] [Module K E]
    [Ring D] [Algebra ℚ D]
    (b : Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (d : Basis (Fin 2) K E) (x : H ≃ₗ[K] E)
    (cup : E →ₗ[K] E →ₗ[K] K) (alt : ∀ z, cup z z = 0)
    (target : cup (d 0) (d 1) = 1) (ref : cup (x (b 0)) (x (b 1)) = 1) :
    let U := (LinearMap.toMatrix b d x.toLinearMap).transpose
    U.det = 1 ∧ ∀ a : D,
      U * (LinearMap.toMatrix d d
        (x.toLinearMap.comp ((p (op a)).comp x.symm.toLinearMap))).transpose =
        (LinearMap.toMatrix b b (p (op a))).transpose * U := by
  intro U
  have det := (exceptionCrystalAction b d (LinearEquiv.refl K H) x
    (fun a : D => p (op a)) cup alt target ref).1
  refine ⟨?_, fun a => firstRowArrow b d d x x _ _ ?_⟩
  · unfold U
    rw [Matrix.det_transpose]
    exact det
  · intro z
    change x (p (op a) (x.symm (x z))) = x (p (op a) z)
    rw [x.symm_apply_apply]

#print axioms firstRowArrow
#print axioms firstRowAtLift
end Q484.Crystal.NeroFirstCopy
