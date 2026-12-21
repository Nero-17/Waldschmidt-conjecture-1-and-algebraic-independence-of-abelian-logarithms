import Q484.Crystal.LocalQTrue23
import Q484.Crystal.LocalQuotient23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy

theorem localQJoin23 {F k K V W H : Type} [Field F] [Field k] [NormedField K]
    [Algebra k K] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module K H]
    (σ : F →+* K) (τ : F →+* k) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (b : Module.Basis (Fin 2) k V) (c : Module.Basis (Fin 2) k W)
    (Q : V →ₗ[k] W) (A : Matrix (Fin 2) (Fin 2) F)
    (matrix : (LinearMap.toMatrix b c Q).transpose = A.map τ)
    (x : H ≃ₗ[K] (K ⊗[k] W)) (y : H ≃ₗ[K] (K ⊗[k] V))
    (p : Module.End K H) (z : H)
    (det : (LinearMap.toMatrix (b.baseChange K) (c.baseChange K)
      (Q.baseChange K)).det ≠ 0)
    (comm : (Q.baseChange K) (y z) = x (p z))
    (source : ∀ i, (c.baseChange K).repr (x (p z)) i ∈ fixedUniqueClosure σ) :
    ∀ i, (b.baseChange K).repr (y z) i ∈ fixedUniqueClosure σ := by
  exact localQuotient23 (fixedUniqueClosure σ) (b.baseChange K) (c.baseChange K)
    (Q.baseChange K) x y p z det (localQTrue23 σ τ extend b c Q A matrix) comm source

#print axioms localQJoin23

end Q484.Crystal.NeroFirstCopy
