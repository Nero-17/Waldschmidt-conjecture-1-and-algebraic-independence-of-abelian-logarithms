import Q484.Crystal.ExceptionNatural
namespace Q484.Crystal
open Module TensorProduct
variable {k K E Q C D : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup E] [Module k E] [AddCommGroup Q] [Module k Q]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- Rational Berthelot--Ogus comparison is natural for the quotient.
Use inverse pullback for the algebraic change from source to quotient. -/
theorem exceptionComparisonSquare
    (b : Basis (Fin 2) k E) (d : Basis (Fin 2) k Q) (q : Q ≃ₗ[k] E)
    (source : C ≃ₗ[K] (K ⊗[k] E)) (target : D ≃ₗ[K] (K ⊗[k] Q))
    (pull : D →ₗ[K] C)
    (natural : ∀ x, q.toLinearMap.baseChange K (target x) = source (pull x))
    (u : Module.End K C) (v : Module.End K D)
    (square : ∀ x, u (pull x) = pull (v x)) :
    let a := source.toLinearMap.comp (u.comp source.symm.toLinearMap)
    let t := target.toLinearMap.comp (v.comp target.symm.toLinearMap)
    (algebraMap k K).mapMatrix (exceptionInversePullback b d q).val *
      LinearMap.toMatrix (b.baseChange K) (b.baseChange K) a =
      LinearMap.toMatrix (d.baseChange K) (d.baseChange K) t *
        (algebraMap k K).mapMatrix (exceptionInversePullback b d q).val := by
  intro a t
  apply exceptionNatural b d q a t
  intro x
  obtain ⟨y,rfl⟩ := target.surjective x
  change source (u (source.symm (q.toLinearMap.baseChange K (target y)))) =
    q.toLinearMap.baseChange K (target (v (target.symm (target y))))
  rw [natural, source.symm_apply_apply, target.symm_apply_apply, natural, square]

#print axioms exceptionComparisonSquare
end Q484.Crystal
