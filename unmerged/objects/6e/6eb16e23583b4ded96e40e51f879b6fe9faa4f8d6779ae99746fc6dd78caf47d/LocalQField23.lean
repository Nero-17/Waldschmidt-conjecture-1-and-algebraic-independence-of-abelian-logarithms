import Q484.Crystal.LocalQSource23
import Q484.Crystal.LocalActionField23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal

theorem localQField23 {F k K V W H : Type} [Field F] [Field k] [NormedField K]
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
    (T : Module.End K (K ⊗[k] W)) (inter : ∀ a, x (p a) = T (x a))
    (hT : ∀ i j, LinearMap.toMatrix (c.baseChange K) (c.baseChange K) T i j ∈ fixedUniqueClosure σ)
    (hx : ∀ i j, LinearMap.toMatrix z (c.baseChange K) x.toLinearMap i j ∈ fixedUniqueClosure σ)
    (hd : (LinearMap.toMatrix z (c.baseChange K) x.toLinearMap).det = 1) :
    ∀ j i, (b.baseChange K).repr (y (z j)) i ∈ fixedUniqueClosure σ := by
  have hp := localActionField23 (fixedUniqueClosure σ) x z (c.baseChange K) p T inter hT hx hd
  refine localQSource23 σ τ extend r b c Q A matrix hA x y p z comm ?_ ?_
  · intro j i
    simpa only [LinearMap.toMatrix_apply] using hp i j
  · intro j i
    simpa only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe] using hx i j

#print axioms localQField23
end Q484.Crystal.NeroFirstCopy
