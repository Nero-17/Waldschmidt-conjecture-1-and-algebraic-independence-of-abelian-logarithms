import Q484.Crystal.ExceptionNeroFirstManyAlgebraic
import Q484.Crystal.LocalQSmall23

namespace Q484.Crystal.NeroFirstCopy

theorem localQTrue23 {F k K U V : Type} [Field F] [Field k] [NormedField K]
    [Algebra k K] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (σ : F →+* K) (τ : F →+* k) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (b : Module.Basis (Fin 2) k U) (c : Module.Basis (Fin 2) k V)
    (Q : U →ₗ[k] V) (A : Matrix (Fin 2) (Fin 2) F)
    (matrix : (LinearMap.toMatrix b c Q).transpose = A.map τ) :
    ∀ i j, LinearMap.toMatrix (b.baseChange K) (c.baseChange K)
      (Q.baseChange K) i j ∈ fixedUniqueClosure σ := by
  have h : LinearMap.toMatrix (b.baseChange K) (c.baseChange K) (Q.baseChange K) =
      (LinearMap.toMatrix b c Q).map (algebraMap k K) := by
    ext i j
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M j i)
      (firstMatrixExtend (K := K) b c Q)
  rw [h]
  exact localQSmall23 σ τ (RingHom.ext extend) b c Q A matrix

#print axioms localQTrue23

end Q484.Crystal.NeroFirstCopy
