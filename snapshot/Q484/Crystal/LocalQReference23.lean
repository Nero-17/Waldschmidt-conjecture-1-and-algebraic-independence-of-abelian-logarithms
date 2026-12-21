import Q484.Crystal.LocalQSource23
import Q484.Crystal.LocalActionField23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal

theorem localQReference23 {F k K V W H R : Type} [Field F] [Field k] [NormedField K]
    [CharZero K] [Algebra k K] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    (σ : F →+* K) (τ : F →+* k) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (r : Fin 4) (b : Module.Basis (Fin 2) k V) (c : Module.Basis (Fin 2) k W)
    (Q : V →ₗ[k] W) (A : Matrix (Fin 2) (Fin 2) F)
    (matrix : (LinearMap.toMatrix b c Q).transpose = ((firstQuotientScale r : F) • A).map τ)
    (hA : A.det = 1)
    (x : H ≃ₗ[K] (K ⊗[k] W)) (y : H ≃ₗ[K] (K ⊗[k] V))
    (p : Module.End K H) (z : Module.Basis (Fin 2) K H)
    (comm : ∀ j, (Q.baseChange K) (y (z j)) = x (p (z j)))
    (cm : H ≃ₗ[K] R) (u : Module.Basis (Fin 2) K R) (q : Module.End K R)
    (intertwine : ∀ a, cm (p a) = q (cm a))
    (hq : ∀ i j, LinearMap.toMatrix u u q i j ∈ fixedUniqueClosure σ)
    (hcm : ∀ i j, LinearMap.toMatrix z u cm.toLinearMap i j ∈ fixedUniqueClosure σ)
    (hd : (LinearMap.toMatrix z u cm.toLinearMap).det = 1)
    (hx : ∀ j i, (c.baseChange K).repr (x (z j)) i ∈ fixedUniqueClosure σ) :
    ∀ j i, (b.baseChange K).repr (y (z j)) i ∈ fixedUniqueClosure σ := by
  refine localQSource23 σ τ extend r b c Q A matrix hA x y p z comm ?_ hx
  intro j i
  simpa only [LinearMap.toMatrix_apply] using
    Q484.Crystal.localActionField23 (fixedUniqueClosure σ) cm z u p q intertwine hq hcm hd i j

#print axioms localQReference23
end Q484.Crystal.NeroFirstCopy
