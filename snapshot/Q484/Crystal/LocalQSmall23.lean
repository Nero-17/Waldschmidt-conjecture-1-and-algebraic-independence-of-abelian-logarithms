import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q484.Crystal.NeroFirstCopy

theorem localQSmall23 {F k K U V : Type*} [Field F] [Field k] [NormedField K]
    [Algebra k K] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (σ : F →+* K) (τ : F →+* k) (hext : (algebraMap k K).comp τ = σ)
    (b : Module.Basis (Fin 2) k U) (c : Module.Basis (Fin 2) k V)
    (Q : U →ₗ[k] V) (A : Matrix (Fin 2) (Fin 2) F)
    (matrix : (LinearMap.toMatrix b c Q).transpose = A.map τ) :
    ∀ i j, ((LinearMap.toMatrix b c Q).map (algebraMap k K)) i j ∈
      fixedUniqueClosure σ := by
  intro i j
  have h : LinearMap.toMatrix b c Q i j = τ (A j i) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M j i) matrix
  have hσ : algebraMap k K (τ (A j i)) = σ (A j i) :=
    DFunLike.congr_fun hext (A j i)
  change algebraMap k K (LinearMap.toMatrix b c Q i j) ∈ fixedUniqueClosure σ
  rw [h, hσ]
  exact (fixedUniqueClosureMap σ (A j i)).property

#print axioms localQSmall23

end Q484.Crystal.NeroFirstCopy
