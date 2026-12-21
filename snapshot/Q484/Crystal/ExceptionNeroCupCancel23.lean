import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open Module

theorem cupCancel23 {K H Z V : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup Z] [Module K Z] [AddCommGroup V] [Module K V]
    (b : Basis (Fin 2) K H) (f : Basis (Fin 2) K Z) (d : Basis (Fin 2) K V)
    (x : H ≃ₗ[K] V) (y : H ≃ₗ[K] Z) (q : Z →ₗ[K] V) (p : Module.End K H)
    (nat : ∀ z, q (y z) = x (p z))
    (source : (LinearMap.toMatrix b d x.toLinearMap).det = 1)
    (deg : (LinearMap.toMatrix b b p).det = (LinearMap.toMatrix f d q).det)
    (nonzero : (LinearMap.toMatrix f d q).det ≠ 0) :
    (LinearMap.toMatrix b f y.toLinearMap).det = 1 := by
  have h : q.comp y.toLinearMap = x.toLinearMap.comp p := LinearMap.ext nat
  have eq := congrArg (fun u : H →ₗ[K] V => (LinearMap.toMatrix b d u).det) h
  change (LinearMap.toMatrix b d (q.comp y.toLinearMap)).det =
    (LinearMap.toMatrix b d (x.toLinearMap.comp p)).det at eq
  rw [LinearMap.toMatrix_comp b f d, LinearMap.toMatrix_comp b b d,
    Matrix.det_mul, Matrix.det_mul, source, one_mul, deg] at eq
  exact mul_left_cancel₀ nonzero (eq.trans (mul_one _).symm)

#print axioms cupCancel23
end Q484.Crystal.NeroFirstCopy
