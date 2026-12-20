import Q484.Crystal.LocalQDetJoin23
import Q484.Crystal.LocalAction23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal

theorem localQSource23 {F k K V W H : Type} [Field F] [Field k] [NormedField K]
    [CharZero K] [Algebra k K] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module K H]
    (σ : F →+* K) (τ : F →+* k) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (r : Fin 4) (b : Module.Basis (Fin 2) k V) (c : Module.Basis (Fin 2) k W)
    (Q : V →ₗ[k] W) (A : Matrix (Fin 2) (Fin 2) F)
    (matrix : (LinearMap.toMatrix b c Q).transpose = ((firstQuotientScale r : F) • A).map τ)
    (hA : A.det = 1)
    (x : H ≃ₗ[K] (K ⊗[k] W)) (y : H ≃ₗ[K] (K ⊗[k] V))
    (p : Module.End K H) (z : Module.Basis (Fin 2) K H)
    (comm : ∀ j, (Q.baseChange K) (y (z j)) = x (p (z j)))
    (hp : ∀ j i, z.repr (p (z j)) i ∈ fixedUniqueClosure σ)
    (hx : ∀ j i, (c.baseChange K).repr (x (z j)) i ∈ fixedUniqueClosure σ) :
    ∀ j i, (b.baseChange K).repr (y (z j)) i ∈ fixedUniqueClosure σ := by
  intro j
  exact localQDetJoin23 σ τ extend r b c Q A matrix hA x y p (z j) (comm j)
    (localAction23 (fixedUniqueClosure σ) z p x (c.baseChange K) hp hx j)

#print axioms localQSource23
end Q484.Crystal.NeroFirstCopy

