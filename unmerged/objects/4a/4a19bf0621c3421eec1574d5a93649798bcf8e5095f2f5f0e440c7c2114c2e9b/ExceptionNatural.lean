import Mathlib

namespace Q484.Crystal
open Module TensorProduct
variable {k K E Q : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup E] [Module k E] [AddCommGroup Q] [Module k Q]

/-- The change from the original curve to the quotient uses the
inverse pullback in the two algebraic de Rham bases. -/
noncomputable def exceptionInversePullback (b : Basis (Fin 2) k E)
    (d : Basis (Fin 2) k Q) (q : Q ≃ₗ[k] E) : (Matrix (Fin 2) (Fin 2) k)ˣ where
  val := LinearMap.toMatrix b d q.symm.toLinearMap
  inv := LinearMap.toMatrix d b q.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp]
    have h : q.symm.toLinearMap.comp q.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => q.symm_apply_apply x
    rw [h, LinearMap.toMatrix_id]
  inv_val := by
    rw [← LinearMap.toMatrix_comp]
    have h : q.toLinearMap.comp q.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => q.apply_symm_apply x
    rw [h, LinearMap.toMatrix_id]

theorem exceptionNatural (b : Basis (Fin 2) k E)
    (d : Basis (Fin 2) k Q) (q : Q ≃ₗ[k] E)
    (a : Module.End K (K ⊗[k] E)) (t : Module.End K (K ⊗[k] Q))
    (comm : ∀ x, a (q.toLinearMap.baseChange K x) = q.toLinearMap.baseChange K (t x)) :
    (algebraMap k K).mapMatrix (exceptionInversePullback b d q).val *
      LinearMap.toMatrix (b.baseChange K) (b.baseChange K) a =
      LinearMap.toMatrix (d.baseChange K) (d.baseChange K) t *
        (algebraMap k K).mapMatrix (exceptionInversePullback b d q).val := by
  let T := (algebraMap k K).mapMatrix (exceptionInversePullback b d q).val
  let P := (algebraMap k K).mapMatrix (exceptionInversePullback b d q).inv
  have tp : T * P = 1 := by
    unfold T P
    rw [← map_mul, Units.val_inv, map_one]
  have pt : P * T = 1 := by
    unfold T P
    rw [← map_mul, Units.inv_val, map_one]
  have hp : P = LinearMap.toMatrix (d.baseChange K) (b.baseChange K)
      (q.toLinearMap.baseChange K) := by
    ext i j
    change algebraMap k K ((LinearMap.toMatrix d b q.toLinearMap) i j) = _
    simp [LinearMap.toMatrix_apply, Basis.baseChange_apply,
      LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul, Algebra.smul_def]
  have h : LinearMap.toMatrix (b.baseChange K) (b.baseChange K) a * P =
      P * LinearMap.toMatrix (d.baseChange K) (d.baseChange K) t := by
    rw [hp, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    apply congrArg (LinearMap.toMatrix (d.baseChange K) (b.baseChange K))
    exact LinearMap.ext comm
  have e := congrArg (fun Z => T * Z * T) h
  rw [mul_assoc T _ T, mul_assoc _ P T, pt, mul_one,
    ← mul_assoc T P, tp, one_mul] at e
  exact e

#print axioms exceptionNatural
end Q484.Crystal

