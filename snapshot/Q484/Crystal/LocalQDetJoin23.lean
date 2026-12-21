import Q484.Crystal.LocalQJoin23
import Q484.Crystal.ExceptionNeroCupQDet23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal

theorem localQDetJoin23 {F k K V W H : Type} [Field F] [Field k] [NormedField K]
    [CharZero K] [Algebra k K] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module K H]
    (σ : F →+* K) (τ : F →+* k) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (r : Fin 4) (b : Module.Basis (Fin 2) k V) (c : Module.Basis (Fin 2) k W)
    (Q : V →ₗ[k] W) (A : Matrix (Fin 2) (Fin 2) F)
    (matrix : (LinearMap.toMatrix b c Q).transpose = ((firstQuotientScale r : F) • A).map τ)
    (hA : A.det = 1)
    (x : H ≃ₗ[K] (K ⊗[k] W)) (y : H ≃ₗ[K] (K ⊗[k] V))
    (p : Module.End K H) (z : H)
    (comm : (Q.baseChange K) (y z) = x (p z))
    (source : ∀ i, (c.baseChange K).repr (x (p z)) i ∈ fixedUniqueClosure σ) :
    ∀ i, (b.baseChange K).repr (y z) i ∈ fixedUniqueClosure σ := by
  have hd := cupQDet23 (K := K) r τ A b c Q matrix hA
  refine localQJoin23 σ τ extend b c Q ((firstQuotientScale r : F) • A)
    matrix x y p z ?_ comm source
  rw [hd.1]
  exact hd.2

#print axioms localQDetJoin23

end Q484.Crystal.NeroFirstCopy
