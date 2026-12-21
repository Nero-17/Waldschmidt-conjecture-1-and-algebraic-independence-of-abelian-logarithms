import JTTreeKernel
import Mathlib.RingTheory.TensorProduct.Basic

namespace Q484.Curve
open scoped TensorProduct

noncomputable def tensor_geometric_points (k C R : Type*)
    [Field k] [Field C] [Algebra k C] [CommRing R] [Algebra k R] :
    (C ⊗[k] R →ₐ[C] C) ≃ (R →ₐ[k] C) where
  toFun f := (f.restrictScalars k).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[k] C ⊗[k] R)
  invFun g := Algebra.TensorProduct.lift (AlgHom.id C C) g
    (fun _ _ => Commute.all _ _)
  left_inv f := by
    apply AlgHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c r =>
      rw [Algebra.TensorProduct.lift_tmul]
      change c * f (1 ⊗ₜ[k] r) = f (c ⊗ₜ[k] r)
      have h : f (c • ((1 : C) ⊗ₜ[k] r)) = c • f ((1 : C) ⊗ₜ[k] r) :=
        f.toLinearMap.map_smul c ((1 : C) ⊗ₜ[k] r)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul] at h
      exact h.symm
  right_inv g := by
    apply AlgHom.ext
    intro r
    change Algebra.TensorProduct.lift (AlgHom.id C C) g
      (fun _ _ => Commute.all _ _) ((1 : C) ⊗ₜ[k] r) = g r
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem lattice_base_change_branch {k R C V Y Z ι : Type*}
    [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Module.Finite k R] [Field C] [Algebra k C]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [AddCommGroup Z]
    (q : V →+ Z) (basis : Module.Basis ι ℤ q.ker) (i : ι)
    (points : {y : Y // (2 : ℕ) • y = 0} ≃ (R →ₐ[k] k))
    (complexPoints : {z : Z // (2 : ℕ) • z = 0} ≃ (C ⊗[k] R →ₐ[C] C)) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 :=
  finite_kernel_descent_two points
    (complexPoints.trans (tensor_geometric_points k C R)) (lattice_two_point q basis i)

end Q484.Curve
